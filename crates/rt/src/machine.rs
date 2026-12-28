//! The machine (docs/proposals/fast-runtime.md, stage 2): runs the code of
//! [`crate::code`] with its own frame stack on the heap, so a program's
//! recursion never recurses in Rust. Deep recursion costs heap memory, the
//! same in the CLI and in WebAssembly, and is bounded by the frame limit.
//!
//! - **Registers.** All frames' registers are one `Vec`; a frame is a
//!   window of it from its `base`. A call puts the arguments in the new
//!   window's first registers.
//! - **Calls.** A saturated call of a known global pushes a frame directly.
//!   A call of a function value goes through `apply` (eval/apply): too few
//!   arguments make a partial application; too many call it with as many
//!   as it takes, then apply the result to the rest ([`Ret::Apply`]).
//!   `apply`, `enter` and the effect natives take their arguments on top of
//!   the registers, above the top frame's window, where a pushed frame's
//!   window then starts: a call allocates no vector of arguments.
//! - **Tail calls** replace the current frame, so a loop runs in constant
//!   space.
//! - **Returns.** Each frame says where its result goes ([`Ret`]): a
//!   register of its caller, the host, a constant's cache, the rest of an
//!   over-application, or the next step of `Text.fold`.
//! - **Constants** are computed when first used, then kept.
//! - **Limits.** Each frame entered is a step; the steps between two
//!   operations or ticks, and the frames, are bounded by [`Limits`], as for
//!   the reference evaluator, and running out is a [`ResourceError`].

use crate::cells;
use crate::value_census::{new_fun, new_handler};
use std::rc::Rc;
use std::sync::Arc;

use smallvec::SmallVec;

use stitchwort_core::ResourceError;

use crate::code::{Image, Instr, MOVE, NO_REG, Reg, compile};
use crate::effect::{
    EffectCounts, EffectOp, Handler, Resume, StateRun, StateStep, TranslateResume, delay_k, done_k,
    field, forwarded, handler_for, jump_k, resume_lazily, skipped, split_call, state_handler,
    state_k, state_step,
};
use crate::ir::{GlobalId, GlobalKind, HoleOp, PrimOp, Program, Shapes};
use crate::natives::{ArrayNative, BytesNative, TextNative};
use crate::prims;
use crate::profile::{Profile, Profiler, Sampling};
pub use crate::shared::Limits;
use crate::shared::{Ticks, arity, body_name, deepest};
use crate::value::{Fields, Fun, Value};
use stitchwort_core::collections::HashMap;

/// Where a frame's result goes.
enum Ret {
    /// To this register (an index into all registers) of the caller.
    Reg(u32),
    /// Back to the host: the run ends.
    Host,
    /// Constant `g`'s value: kept, and put in register `to`.
    Const { g: u32, to: u32 },
    /// Constant `g`'s value, for the host.
    ConstHost(u32),
    /// Applied to these arguments, with the result going to the `Ret`.
    Apply(Box<(Vec<Value>, Ret)>),
    /// The accumulator of a `Text.fold`, for its next step.
    Fold(Box<Fold>),
    /// A computation, for the effect runtime's loop to go on with
    /// ([`crate::effect`]).
    Eff(Box<EffRet>),
    /// The argument of this function, with the result going to the `Ret`.
    Then(Box<(Value, Ret)>),
    /// An operation, a `translate` has mapped: `Call` of it and this
    /// resumption goes to the `Ret`.
    Inject(Box<(Value, Ret)>),
    /// A state-passing handler's clause's result, for the operation whose
    /// resumption this is: a jump goes on with the loop, anything else goes
    /// to the `Ret`.
    Step(Box<(Rc<Fun>, Ret)>),
}

/// The effect runtime's loop, waiting for a continuation's computation:
/// its handler, what is still pending after it, the state (a state-passing
/// handler's; otherwise erased), and where the loop's result goes.
struct EffRet {
    handler: Rc<Handler>,
    pending: Value,
    state: Value,
    ret: Ret,
}

/// A `Text.fold f z t` in progress: `f` is applied to each of the first
/// `end` characters of `t` and the accumulator, from the last.
struct Fold {
    f: Value,
    text: crate::text::Text,
    end: usize,
    ret: Ret,
}

struct Frame {
    code: u32,
    pc: u32,
    base: u32,
    /// The closure whose code this is, for what it captured.
    env: Option<Rc<Fun>>,
    ret: Ret,
}

pub(crate) struct State {
    regs: Vec<Value>,
    frames: Vec<Frame>,
    /// Each global's value, once known: a constant's, or a function value.
    pub(crate) globals: Vec<Option<Value>>,
    /// Each capture-free lambda's shared closure, once built.
    statics: Vec<Option<Value>>,
    pub(crate) steps: u64,
    /// The run's ticks, the runner's and `%tick()`'s.
    ticks: Ticks,
    limits: Limits,
    scratch: Vec<Value>,
    /// The effect runtime's work so far.
    pub(crate) counts: EffectCounts,
    /// When the frame limit was hit: the codes with the most pending frames,
    /// and how many each had ([`Machine::depth_report`]).
    deepest: Vec<(u32, usize)>,
    /// The code the run last stopped in with [`ResourceError::Unreachable`]
    /// ([`Machine::unreachable_at`]).
    reached: Option<u32>,
    /// Instructions executed so far by [`run`], added to the thread's total
    /// ([`instructions_executed`]) as each run ends.
    executed: u64,
    /// The profiler, for `run --profile` ([`crate::profile`]).
    profile: Option<Box<Profiler>>,
}

/// The program a machine runs: borrowed, or shared with whatever else holds
/// it (a live run that outlives its caller's borrow, [`crate::run::LiveRun`]).
enum Held<'p> {
    Borrowed(&'p Program),
    Shared(Rc<Program>),
}

impl std::ops::Deref for Held<'_> {
    type Target = Program;

    fn deref(&self) -> &Program {
        match self {
            Held::Borrowed(program) => program,
            Held::Shared(program) => program,
        }
    }
}

/// A program, compiled, with its state between runs (the constants
/// computed so far).
pub struct Machine<'p> {
    program: Held<'p>,
    image: Image,
    st: State,
}

type Result<T> = std::result::Result<T, ResourceError>;

/// A delivery: a value and where it goes.
type Pending = Option<(Value, Ret)>;

impl<'p> Machine<'p> {
    pub fn new(program: &'p Program, limits: Limits) -> Machine<'p> {
        Machine::holding(Held::Borrowed(program), limits)
    }

    /// [`Machine::new`] for a program it shares, so it borrows nothing.
    pub fn shared(program: Rc<Program>, limits: Limits) -> Machine<'static> {
        Machine::holding(Held::Shared(program), limits)
    }

    /// [`Machine::new`] with `image`, the program's compiled image
    /// (`code::compile`), already made.
    pub fn with_image(program: &'p Program, image: Image, limits: Limits) -> Machine<'p> {
        Machine::holding_image(Held::Borrowed(program), image, limits)
    }

    fn holding(program: Held<'p>, limits: Limits) -> Machine<'p> {
        // Built before `program` moves in.
        let image = compile(&program);
        Machine::holding_image(program, image, limits)
    }

    fn holding_image(program: Held<'p>, image: Image, limits: Limits) -> Machine<'p> {
        Machine {
            image,
            st: State {
                regs: Vec::new(),
                frames: Vec::new(),
                globals: vec![None; program.globals.len()],
                statics: vec![None; program.lambdas.len()],
                steps: 0,
                ticks: Ticks::default(),
                limits,
                scratch: Vec::new(),
                counts: EffectCounts::default(),
                deepest: Vec::new(),
                reached: None,
                executed: 0,
                profile: None,
            },
            program,
        }
    }

    /// Profiles everything the machine runs from now on: calls and time
    /// per definition ([`crate::profile`]), in the profile returned.
    pub fn start_profile(&mut self, sampling: Sampling) -> Arc<Profile> {
        let profiler = Profiler::new(&self.program, &self.image, sampling);
        let profile = profiler.profile();
        self.st.profile = Some(Box::new(profiler));
        profile
    }

    /// The effect runtime's work so far ([`crate::effect`]), for tests.
    pub fn effect_counts(&self) -> EffectCounts {
        self.st.counts
    }

    pub fn reset_effect_counts(&mut self) {
        self.st.counts = EffectCounts::default();
    }

    /// Computation `c` run up to its first operation: `Done v`, or
    /// `Call o rest` with whatever was pending in `c` inside `rest`. For a
    /// runner that takes computations apart (the `IO` runner, [`crate::run`]),
    /// since a computation may be a `Bind` node.
    pub fn step_comp(&mut self, c: Value) -> Result<Value> {
        let pending = self.st.eff_run(
            &self.program,
            &self.image,
            c,
            Value::Erased,
            new_handler(Handler::Step),
            Value::Erased,
            Ret::Host,
        );
        self.finish(pending)
    }

    /// After the run stopped for recursing too deeply: which functions had
    /// the most pending calls, as "`List.append` (120000 calls), …". A
    /// function value that isn't a definition is "a lambda".
    /// After the run stopped with [`ResourceError::Unreachable`]: the full
    /// name of the global it stopped in (an open goal's is `half.?1`), if
    /// it was a global's body.
    pub fn unreachable_at(&self) -> Option<Rc<str>> {
        let code = self.st.reached?;
        let g = crate::shared::global_of_code(&self.image.global_code, &self.image.folds, code)?;
        Some(self.program.globals[g].name.clone())
    }

    /// What a copy note calls the body `code`: the global it is, or an
    /// anonymous function.
    pub fn code_name(&self, code: u32) -> Option<String> {
        if code == prims::NO_SITE {
            return None;
        }
        Some(body_name(
            &self.image.global_code,
            self.image.entry_code,
            |g| &self.program.globals[g].name,
            code,
        ))
    }

    pub fn depth_report(&self) -> Option<String> {
        crate::shared::depth_report(&self.st.deepest, &self.image.folds, |code| {
            body_name(
                &self.image.global_code,
                self.image.entry_code,
                |g| &self.program.globals[g].name,
                code,
            )
        })
    }

    /// How many registers the register stack has room for: the most the
    /// run has needed at once, rounded up to a power of two.
    pub fn register_capacity(&self) -> usize {
        self.st.regs.capacity()
    }

    /// The compiled code it runs.
    pub fn image(&self) -> &Image {
        &self.image
    }

    pub fn shapes(&self) -> &Shapes {
        &self.program.shapes
    }

    /// The program it runs.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Starts a new stretch of steps (after an operation or a tick).
    pub fn reset_steps(&mut self) {
        self.st.steps = 0;
    }

    /// The value of the program's entry.
    pub fn entry(&mut self) -> Result<Value> {
        let code = self.image.entry_code;
        let pushed = self.st.push(&self.image, code, 0, None, Ret::Host);
        self.finish(pushed.map(|()| None))
    }

    /// The value of global `g`.
    pub fn global(&mut self, g: GlobalId) -> Result<Value> {
        if let Some(v) = &self.st.globals[g.0 as usize] {
            return Ok(v.clone());
        }
        match &self.program.globals[g.0 as usize].kind {
            GlobalKind::Constant { .. } => {
                let code = self.image.global_code[g.0 as usize].expect("a constant has code");
                let pushed = self
                    .st
                    .push(&self.image, code, 0, None, Ret::ConstHost(g.0));
                self.finish(pushed.map(|()| None))
            }
            _ => Ok(self.st.function_value(&self.program, g.0)),
        }
    }

    /// `f` applied to `args`.
    pub fn call(&mut self, f: Value, args: impl IntoIterator<Item = Value>) -> Result<Value> {
        let n = self.st.put_args(args);
        let pending = self.st.apply(&self.program, &self.image, f, n, Ret::Host);
        self.finish(pending)
    }

    /// Runs until the host gets a value; on an error, the pending frames
    /// are dropped.
    fn finish(&mut self, pending: Result<Pending>) -> Result<Value> {
        let result = pending.and_then(|p| run(&self.program, &self.image, &mut self.st, p));
        count_instructions(std::mem::take(&mut self.st.executed));
        if result.is_err() {
            self.st.release_failed(&self.image);
        }
        result
    }
}

thread_local! {
    static EXECUTED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// How many instructions the machine has executed on this thread so far,
/// summed as each run ends: what `run --native --verbose` reports, which is
/// 0 when the machine ran nothing (stage NO4 of
/// docs/proposals/native-only.md). In every build, since the test tiers run
/// release binaries; an increment per instruction, in the machine's state,
/// is little next to the instruction.
pub fn instructions_executed() -> u64 {
    EXECUTED.with(std::cell::Cell::get)
}

/// Adds a run's instructions to the thread's total.
fn count_instructions(n: u64) {
    EXECUTED.with(|total| total.set(total.get() + n));
}

impl crate::run::Executor for Machine<'_> {
    fn effect_work(&self) -> Option<EffectCounts> {
        Some(self.effect_counts())
    }

    fn entry(&mut self) -> Result<Value> {
        Machine::entry(self)
    }

    fn call(&mut self, f: Value, args: Vec<Value>) -> Result<Value> {
        Machine::call(self, f, args)
    }

    fn step_comp(&mut self, c: Value) -> Result<Value> {
        Machine::step_comp(self, c)
    }

    fn reset_steps(&mut self) {
        Machine::reset_steps(self);
    }

    fn ticks(&mut self) -> &mut Ticks {
        &mut self.st.ticks
    }

    fn shapes(&self) -> &Shapes {
        Machine::shapes(self)
    }

    fn main_row(&self) -> crate::ir::MainRow {
        self.program().main_row
    }

    fn depth_report(&self) -> Option<String> {
        Machine::depth_report(self)
    }

    fn code_name(&self, code: u32) -> Option<String> {
        Machine::code_name(self, code)
    }

    fn unreachable_at(&self) -> Option<Rc<str>> {
        Machine::unreachable_at(self)
    }
}

impl State {
    /// After a failed run: drops everything pending, outermost first: every
    /// frame's closure and pending return, then every register, then a
    /// tail call's fetched arguments.
    fn release_failed(&mut self, image: &Image) {
        // First the copies of lent values, which native code holds without
        // a count and so doesn't drop: in each frame, those its code holds
        // where it stopped (a frame's `pc` is past the instruction it was
        // in), and a failed tail call's arguments to borrowed parameters.
        // Each body's table is made once: running out of frames can leave
        // millions of frames of one recursive walk.
        let mut plain: Option<Vec<bool>> = None;
        let mut tables: HashMap<u32, Vec<Vec<Reg>>> = HashMap::default();
        for frame in &self.frames {
            let code = &image.codes[frame.code as usize];
            if !code.borrowed.iter().any(|b| *b) {
                continue;
            }
            let table = tables.entry(frame.code).or_insert_with(|| {
                let plain =
                    plain.get_or_insert_with(|| image.pool.iter().map(|v| !v.owns()).collect());
                crate::borrow::lent_table(code, plain)
            });
            let at = (frame.pc as usize).saturating_sub(1);
            for &r in table.get(at).map_or(&[][..], Vec::as_slice) {
                forget(std::mem::take(
                    &mut self.regs[frame.base as usize + r as usize],
                ));
            }
        }
        if let Some(top) = self.frames.last()
            && !self.scratch.is_empty()
            && let Some(Instr::TailCall { g, .. }) = image.codes[top.code as usize]
                .instrs
                .get((top.pc as usize).saturating_sub(1))
        {
            let callee = &image.codes[image.global_code[*g as usize].expect("code") as usize];
            for (j, v) in self.scratch.iter_mut().enumerate() {
                if callee.borrows(j) {
                    forget(std::mem::take(v));
                }
            }
        }
        self.frames.clear();
        self.regs.clear();
        self.scratch.clear();
    }

    /// A function value for global `g` (a function or a native), or a
    /// native without runtime arguments (`Delay`, a type): erased.
    fn function_value(&mut self, program: &Program, g: u32) -> Value {
        if let Some(v) = &self.globals[g as usize] {
            return v.clone();
        }
        let v = match &program.globals[g as usize].kind {
            GlobalKind::Native(op) if op.arity() == 0 => Value::Erased,
            _ => Value::Fun(new_fun(Fun::Global(g))),
        };
        self.globals[g as usize] = Some(v.clone());
        v
    }

    /// Records which functions the pending frames belong to: the three with
    /// the most.
    #[cold]
    fn note_deepest(&mut self) {
        self.deepest = deepest(self.frames.iter().map(|frame| frame.code));
    }

    /// Tells the profiler, if there is one, that the top frame has just
    /// been pushed, or (`tail`) replaced. Off, this is the only cost.
    #[inline(always)]
    fn profile_entered(&mut self, image: &Image, tail: bool) {
        if self.profile.is_none() {
            return;
        }
        let depth = self.frames.len() - 1;
        let code = self.frames[depth].code;
        let first_arg = if image.codes[code as usize].params > 0 {
            let base = self.frames[depth].base as usize;
            Some(&self.regs[base])
        } else {
            None
        };
        if let Some(profiler) = &mut self.profile {
            profiler.entered(code, depth, tail, first_arg);
        }
    }

    #[inline]
    fn enter_frame(&mut self) -> Result<()> {
        self.steps += 1;
        if self.steps > self.limits.steps {
            return Err(ResourceError::Work);
        }
        if self.frames.len() >= self.limits.frames {
            self.note_deepest();
            return Err(ResourceError::Depth);
        }
        Ok(())
    }

    /// What native operation `op` on `args` costs beyond its frame: its big
    /// numbers' words, when they count ([`Limits::number_words`]).
    #[inline]
    fn number_cost(&self, op: PrimOp, args: &[&Value]) -> u64 {
        if self.limits.number_words {
            prims::number_cost(op, args)
        } else {
            0
        }
    }

    /// Charges `cost` steps (from [`State::number_cost`]).
    #[inline]
    fn charge(&mut self, cost: u64) -> Result<()> {
        if cost > 0 {
            self.steps = self.steps.saturating_add(cost);
            if self.steps > self.limits.steps {
                return Err(ResourceError::Work);
            }
        }
        Ok(())
    }

    /// Charges what a `Bytes` native costs ([`prims::bytes_build_cost`]), or
    /// stops the run where it can't build its result: out of resources for
    /// one too long, and as unreachable code, in the body `code`, for a
    /// byte whose bound was never proved.
    fn charge_bytes(
        &mut self,
        cost: std::result::Result<u64, prims::BytesRefused>,
        code: Option<u32>,
    ) -> Result<()> {
        match cost {
            Ok(cost) => self.charge(cost),
            Err(prims::BytesRefused::TooLong(bytes)) => Err(ResourceError::BytesTooLong(bytes)),
            Err(prims::BytesRefused::UnprovedByte) => {
                self.reached = code;
                Err(ResourceError::Unreachable)
            }
        }
    }

    /// Charges an `Array.replicate` its `cost` ([`prims::replicate_cost`]).
    fn charge_replicate(&mut self, cost: u64) -> Result<()> {
        self.charge(cost)
            .map_err(|_| prims::replicate_refused(cost, self.limits.steps))
    }

    /// Puts `args` on top of the registers, for `apply`, `enter` or
    /// `effect`: how many.
    fn put_args(&mut self, args: impl IntoIterator<Item = Value>) -> usize {
        let before = self.regs.len();
        self.regs.extend(args);
        self.regs.len() - before
    }

    /// Takes the `n` arguments on top of the registers.
    fn take_args(&mut self, n: usize) -> std::vec::Drain<'_, Value> {
        let at = self.regs.len() - n;
        self.regs.drain(at..)
    }

    /// Pushes a frame for `code` with the `n` arguments on top of the
    /// registers, which become its first registers.
    fn push(
        &mut self,
        image: &Image,
        code: u32,
        n: usize,
        env: Option<Rc<Fun>>,
        ret: Ret,
    ) -> Result<()> {
        let base = self.regs.len() - n;
        if let Err(e) = self.enter_frame() {
            // Dropped as when the arguments were a vector passed here.
            drop(ret);
            drop(env);
            self.regs.truncate(base);
            return Err(e);
        }
        grow_regs(
            &mut self.regs,
            base + image.codes[code as usize].regs as usize,
        );
        self.frames.push(Frame {
            code,
            pc: 0,
            base: u32::try_from(base).expect("registers fit"),
            env,
            ret,
        });
        self.profile_entered(image, false);
        Ok(())
    }

    /// Pushes a frame for constant code `code` of closed data
    /// ([`crate::code::data_constants`]), counting no step and no frame:
    /// its value is built as if in place, and nothing in it checks the
    /// limits.
    fn push_uncounted(&mut self, image: &Image, code: u32, ret: Ret) {
        let base = self.regs.len();
        grow_regs(
            &mut self.regs,
            base + image.codes[code as usize].regs as usize,
        );
        self.frames.push(Frame {
            code,
            pc: 0,
            base: u32::try_from(base).expect("registers fit"),
            env: None,
            ret,
        });
        self.profile_entered(image, false);
    }

    /// Replaces the top frame by one for `code`, with the arguments in
    /// `scratch`.
    fn replace(&mut self, image: &Image, code: u32, env: Option<Rc<Fun>>) -> Result<()> {
        self.steps += 1;
        if self.steps > self.limits.steps {
            return Err(ResourceError::Work);
        }
        let frame = self.frames.last_mut().expect("a frame");
        let base = frame.base as usize;
        frame.code = code;
        frame.pc = 0;
        frame.env = env;
        release(&mut self.regs, base);
        self.regs.append(&mut self.scratch);
        grow_regs(
            &mut self.regs,
            base + image.codes[code as usize].regs as usize,
        );
        self.profile_entered(image, true);
        Ok(())
    }

    /// [`State::apply_program`] by the runtime itself (an effect
    /// continuation, a handler clause, a fold step, over-application),
    /// counted by its caller's line under the `apply-sites` feature.
    #[cfg_attr(feature = "apply-sites", track_caller)]
    #[inline(always)]
    fn apply(
        &mut self,
        program: &Program,
        image: &Image,
        f: Value,
        n: usize,
        ret: Ret,
    ) -> Result<Pending> {
        #[cfg(feature = "apply-sites")]
        crate::apply_sites::hit_runtime(std::panic::Location::caller().line());
        self.apply_program(program, image, f, n, ret)
    }

    /// `f` applied to the `n` arguments on top of the registers
    /// (eval/apply), which it takes: a value for `ret` now, or a frame
    /// pushed that will return it there.
    fn apply_program(
        &mut self,
        program: &Program,
        image: &Image,
        mut f: Value,
        n: usize,
        ret: Ret,
    ) -> Result<Pending> {
        let Value::Fun(fun) = &mut f else {
            panic!("internal error: applied {f:?}, which isn't a function")
        };
        // A resumption nothing else holds is taken apart, not copied (as
        // native code's `sw_resume_begin` does).
        if n == 1
            && let Some(resume) = Resume::take_unique(fun)
        {
            let after = Ret::Eff(Box::new(EffRet {
                handler: resume.handler,
                pending: resume.pending,
                state: Value::Erased,
                ret,
            }));
            return self.apply_program(program, image, resume.rest, 1, after);
        }
        let fun = &*fun;
        let (head, held): (&Value, &[Value]) = match &**fun {
            Fun::Pap { head, args } => (head, args),
            _ => (&f, &[]),
        };
        let arity = arity(program, head);
        let total = held.len() + n;
        let at = self.regs.len() - n;
        if !held.is_empty() {
            // The held arguments go below the new ones.
            self.regs.extend(held.iter().cloned());
            self.regs[at..].rotate_right(held.len());
        }
        if total < arity {
            let pap = Fun::Pap {
                head: head.clone(),
                args: crate::value::PapArgs::from_exact(self.regs.drain(at..)),
            };
            return Ok(Some((Value::Fun(new_fun(pap)), ret)));
        }
        let ret = if total > arity {
            let rest = self.regs.drain(at + arity..).collect();
            Ret::Apply(Box::new((rest, ret)))
        } else {
            ret
        };
        self.enter(program, image, head, arity, ret)
    }

    /// Calls `head` (not a partial application) with the `n` arguments on
    /// top of the registers, exactly as many as it takes.
    fn enter(
        &mut self,
        program: &Program,
        image: &Image,
        head: &Value,
        n: usize,
        ret: Ret,
    ) -> Result<Pending> {
        let Value::Fun(fun) = head else {
            unreachable!("a function")
        };
        match &**fun {
            Fun::Global(g) => match &program.globals[*g as usize].kind {
                GlobalKind::Native(PrimOp::Text(TextNative::TextFold)) => {
                    // `Text.fold text initial f`.
                    let mut args = self.take_args(n);
                    let (t, z, f) = (
                        args.next().expect("3"),
                        args.next().expect("3"),
                        args.next().expect("3"),
                    );
                    drop(args);
                    self.fold_start(program, image, f, z, &t, ret)
                }
                GlobalKind::Native(PrimOp::Effect(op)) => self.effect(program, image, *op, n, ret),
                GlobalKind::Native(op) if op.consumes() => {
                    let at = self.regs.len() - n;
                    let args: SmallVec<[Value; 4]> = self.regs.drain(at..).collect();
                    let site = self.frames.last().map_or(prims::NO_SITE, |f| f.code);
                    Ok(Some((
                        prims::eval_owned(&program.shapes, *op, args, site),
                        ret,
                    )))
                }
                GlobalKind::Native(op) => {
                    let at = self.regs.len() - n;
                    if let PrimOp::Array(ArrayNative::Replicate) = op
                        && let Err(e) = self.charge_replicate(prims::replicate_cost(&self.regs[at]))
                    {
                        self.regs.truncate(at);
                        return Err(e);
                    }
                    if let PrimOp::Bytes(BytesNative::Pbkdf2HmacSha256) = op
                        && let Err(e) = self.charge(crate::crypto::steps(&self.regs[at + 2]))
                    {
                        self.regs.truncate(at);
                        return Err(e);
                    }
                    if let PrimOp::Text(TextNative::TextRepeat) = op
                        && let Err(e) = prims::text_repeat_cost(&self.regs[at], &self.regs[at + 1])
                            .map_err(ResourceError::from)
                            .and_then(|cost| self.charge(cost))
                    {
                        self.regs.truncate(at);
                        return Err(e);
                    }
                    if let PrimOp::Text(
                        TextNative::TextAppend | TextNative::TextJoin | TextNative::TextConcat,
                    ) = op
                    {
                        let refs: SmallVec<[&Value; 4]> = self.regs[at..].iter().collect();
                        let cost = prims::text_build_cost(
                            &program.shapes,
                            *op,
                            &refs,
                            self.limits.number_words,
                        );
                        drop(refs);
                        if let Err(e) = cost
                            .map_err(ResourceError::from)
                            .and_then(|cost| self.charge(cost))
                        {
                            self.regs.truncate(at);
                            return Err(e);
                        }
                    }
                    if let PrimOp::Bytes(_) = op {
                        let refs: SmallVec<[&Value; 4]> = self.regs[at..].iter().collect();
                        let cost = prims::bytes_build_cost(
                            &program.shapes,
                            *op,
                            &refs,
                            self.limits.number_words,
                        );
                        drop(refs);
                        if let Err(e) = self.charge_bytes(cost, None) {
                            self.regs.truncate(at);
                            return Err(e);
                        }
                    }
                    if self.limits.number_words {
                        let refs: SmallVec<[&Value; 4]> = self.regs[at..].iter().collect();
                        let cost = self.number_cost(*op, &refs);
                        drop(refs);
                        // Charged before the work is done.
                        if let Err(e) = self.charge(cost) {
                            self.regs.truncate(at);
                            return Err(e);
                        }
                    }
                    let refs: SmallVec<[&Value; 4]> = self.regs[at..].iter().collect();
                    let v = prims::eval(&program.shapes, *op, &refs);
                    drop(refs);
                    self.regs.truncate(at);
                    Ok(Some((v, ret)))
                }
                _ => {
                    let code = image.global_code[*g as usize].expect("a function has code");
                    self.push(image, code, n, None, ret)?;
                    Ok(None)
                }
            },
            Fun::Closure { lambda, .. } => {
                let code = image.lambda_code[*lambda as usize];
                self.push(image, code, n, Some(fun.clone()), ret)?;
                Ok(None)
            }
            Fun::DoneK => {
                let y = self.regs.pop().expect("one argument");
                Ok(Some((done_k(&program.shapes, y), ret)))
            }
            Fun::Resume(lazy, resume) => {
                let y = self.regs.pop().expect("one argument");
                self.resume(program, image, resume, *lazy, y, ret)
            }
            Fun::TranslateK(t) => {
                let y = self.regs.pop().expect("one argument");
                self.resume_translate(program, image, t, y, ret)
            }
            // A state-passing handler's loop, given the state.
            Fun::StateRun(run) => {
                let state = self.regs.pop().expect("one argument");
                let StateRun {
                    handler,
                    rest,
                    arg,
                    pending,
                } = &**run;
                let handler = handler.clone();
                if matches!(rest, Value::Erased) {
                    return self.eff_run(
                        program,
                        image,
                        arg.clone(),
                        pending.clone(),
                        handler,
                        state,
                        ret,
                    );
                }
                let after = Ret::Eff(Box::new(EffRet {
                    handler,
                    pending: pending.clone(),
                    state,
                    ret,
                }));
                let rest = rest.clone();
                self.regs.push(arg.clone());
                self.apply(program, image, rest, 1, after)
            }
            // A state-passing handler's `k y`: the loop from `rest y`, as a
            // function of the state.
            Fun::StateK(resume) => {
                let y = self.regs.pop().expect("one argument");
                Ok(Some((state_k(&program.shapes, resume, y), ret)))
            }
            Fun::JumpK => {
                let mut args = self.take_args(n);
                let (v, s) = (args.next().expect("2"), args.next().expect("2"));
                drop(args);
                Ok(Some((jump_k(v, s), ret)))
            }
            Fun::Jumped(..) => panic!("internal error: a jump applied"),
            Fun::DelayK(capture) => {
                let y = self.regs.pop().expect("one argument");
                Ok(Some((delay_k(capture, y), ret)))
            }
            Fun::Pap { .. } => unreachable!("a partial application's head"),
        }
    }

    fn fold_start(
        &mut self,
        program: &Program,
        image: &Image,
        f: Value,
        z: Value,
        t: &Value,
        ret: Ret,
    ) -> Result<Pending> {
        let text = prims::text_of(t).clone();
        let end = text.len();
        self.fold_step(program, image, z, Fold { f, text, end, ret })
    }

    fn fold_step(
        &mut self,
        program: &Program,
        image: &Image,
        acc: Value,
        mut fold: Fold,
    ) -> Result<Pending> {
        let Some(c) = fold.end.checked_sub(1).and_then(|i| fold.text.get(i)) else {
            return Ok(Some((acc, fold.ret)));
        };
        fold.end -= 1;
        let f = fold.f.clone();
        self.regs.push(prims::char_value(&program.shapes, c));
        self.regs.push(acc);
        self.apply(program, image, f, 2, Ret::Fold(Box::new(fold)))
    }

    // ------------------------------------------------- the effect runtime

    /// One of the effect runtime's natives applied to the `n` arguments on
    /// top of the registers ([`crate::effect`]): a value for `ret` now, or a
    /// frame pushed that will return it there.
    fn effect(
        &mut self,
        program: &Program,
        image: &Image,
        op: EffectOp,
        n: usize,
        ret: Ret,
    ) -> Result<Pending> {
        let s = &program.shapes;
        let args: SmallVec<[Value; 4]> = self.take_args(n).collect();
        let mut args = args.into_iter();
        let mut arg = || args.next().expect("an effect native's arguments");
        match op {
            EffectOp::Bind => {
                let (c, k) = (arg(), arg());
                match c {
                    // `bind (Done x) k = k x`, a direct call: the backend's
                    // invariant (docs/proposals/effect-runtime.md §9.1.4).
                    Value::Data(tag, fields) if tag == s.done => {
                        let x = field(fields, 0);
                        self.regs.push(x);
                        self.apply(program, image, k, 1, ret)
                    }
                    c => {
                        self.counts.binds += 1;
                        Ok(Some((cells::bind_node(s, c, k), ret)))
                    }
                }
            }
            EffectOp::Fold
            | EffectOp::FoldLazy
            | EffectOp::FoldIn
            | EffectOp::FoldForwarding
            | EffectOp::Translate
            | EffectOp::RunPure => {
                let (handler, c) = handler_for(s, op, arg);
                self.eff_run(
                    program,
                    image,
                    c,
                    Value::Erased,
                    handler,
                    Value::Erased,
                    ret,
                )
            }
            EffectOp::FoldState | EffectOp::FoldStateComp => {
                Ok(Some((state_handler(s, op, arg), ret)))
            }
        }
    }

    /// The run loop: computation `c`, with the continuations `pending`
    /// (cells `[k, next]`, never changed once made; `Erased` when empty)
    /// waiting for its result, for `handler`. `Bind` nodes push their
    /// continuation; `Done` pops one and applies it, on a frame whose result
    /// comes back here (`Ret::Eff`), or ends the loop; an operation ends it.
    /// `state` is a state-passing handler's state, erased for the others.
    #[allow(clippy::too_many_arguments)]
    fn eff_run(
        &mut self,
        program: &Program,
        image: &Image,
        mut c: Value,
        mut pending: Value,
        handler: Rc<Handler>,
        state: Value,
        ret: Ret,
    ) -> Result<Pending> {
        let s = &program.shapes;
        loop {
            self.counts.steps += 1;
            self.steps += 1;
            if self.steps > self.limits.steps {
                return Err(ResourceError::Work);
            }
            let Value::Data(tag, fields) = c else {
                panic!("internal error: running {c:?}, which isn't a computation")
            };
            if tag == s.bind_node {
                self.counts.pushes += 1;
                (c, pending) = crate::effect::push_pending(fields, pending);
            } else if tag == s.done {
                if let Value::Data(_, cell) = pending {
                    self.counts.pops += 1;
                    let (k, next) = crate::effect::pop_pending(cell);
                    let x = field(fields, 0);
                    let after = Ret::Eff(Box::new(EffRet {
                        handler,
                        pending: next,
                        state,
                        ret,
                    }));
                    self.regs.push(x);
                    return self.apply(program, image, k, 1, after);
                }
                return match &*handler {
                    Handler::Fold { done, .. } => {
                        let done = done.clone();
                        self.regs.push(field(fields, 0));
                        self.apply(program, image, done, 1, ret)
                    }
                    // `done v s`.
                    Handler::State { done, .. } => {
                        let done = done.clone();
                        let then = Ret::Apply(Box::new((vec![state], ret)));
                        self.regs.push(field(fields, 0));
                        self.apply(program, image, done, 1, then)
                    }
                    Handler::RunPure => Ok(Some((field(fields, 0), ret))),
                    Handler::Translate { .. } | Handler::Step => {
                        Ok(Some((Value::Data(tag, fields), ret)))
                    }
                };
            } else {
                debug_assert_eq!(tag, s.call);
                return self.eff_call(program, image, fields, pending, handler, state, ret);
            }
        }
    }

    /// The run loop reached operation `Call o rest` (`fields`), with
    /// `pending` after it.
    #[allow(clippy::too_many_arguments)]
    fn eff_call(
        &mut self,
        program: &Program,
        image: &Image,
        fields: Fields,
        pending: Value,
        handler: Rc<Handler>,
        state: Value,
        ret: Ret,
    ) -> Result<Pending> {
        let s = &program.shapes;
        if let Handler::Step = &*handler
            && matches!(pending, Value::Erased)
        {
            // Nothing pending: the operation as it is, so that the runner
            // can tell a request in tail position by its `rest`.
            return Ok(Some((Value::Data(s.call, fields), ret)));
        }
        let (o, rest, spare) = split_call(fields);
        let o = match &*handler {
            Handler::Fold {
                forwards: Some(table),
                ..
            } => match forwarded(s, table, o) {
                Ok(o) => {
                    let resume = Resume {
                        handler,
                        rest,
                        pending,
                    };
                    return Ok(Some((skipped(s, &mut self.counts, o, resume, spare), ret)));
                }
                Err(o) => o,
            },
            _ => o,
        };
        // Freed here, before the clause runs, as the cell always was.
        drop(spare);
        let resume = |handler| Resume {
            handler,
            rest,
            pending,
        };
        match &*handler {
            Handler::Fold { call, lazy, .. } => {
                self.counts.routes += 1;
                let (call, lazy) = (call.clone(), *lazy);
                let k = Value::Fun(new_fun(Fun::Resume(lazy, resume(handler))));
                self.regs.extend([o, k]);
                self.apply(program, image, call, 2, ret)
            }
            // `call o k jump s`, its result back to `Ret::Step`.
            Handler::State { call, .. } => {
                self.counts.routes += 1;
                let call = call.clone();
                let k = new_fun(Fun::StateK(resume(handler)));
                let resume = k.clone();
                let k = Value::Fun(k);
                let jump = Value::Fun(crate::value::shared_jump_k());
                let then = Ret::Step(Box::new((resume, ret)));
                self.regs.extend([o, k, jump, state]);
                self.apply(program, image, call, 4, then)
            }
            Handler::Translate { inject, .. } => {
                self.counts.routes += 1;
                let inject = inject.clone();
                let k = Value::Fun(new_fun(Fun::TranslateK(Rc::new(TranslateResume {
                    resume: resume(handler),
                    op: o.clone(),
                }))));
                self.regs.push(o);
                self.apply(program, image, inject, 1, Ret::Inject(Box::new((k, ret))))
            }
            Handler::Step => {
                let k = Value::Fun(new_fun(Fun::Resume(false, resume(handler))));
                Ok(Some((cells::call(s, o, k), ret)))
            }
            Handler::RunPure => panic!("internal error: an operation reached `runPure`"),
        }
    }

    /// Resumption `resume` called with `y`. A lazy one suspends: it gives
    /// `Bind (Done y) r`, `r` the same resumption, not lazy, for whoever runs
    /// the clause's result to resume. Otherwise the rest of the computation
    /// is run for the same handler, from where the operation was.
    fn resume(
        &mut self,
        program: &Program,
        image: &Image,
        resume: &Resume,
        lazy: bool,
        y: Value,
        ret: Ret,
    ) -> Result<Pending> {
        if lazy {
            let c = resume_lazily(&program.shapes, &mut self.counts, resume, y);
            return Ok(Some((c, ret)));
        }
        let after = Ret::Eff(Box::new(EffRet {
            handler: resume.handler.clone(),
            pending: resume.pending.clone(),
            state: Value::Erased,
            ret,
        }));
        let rest = resume.rest.clone();
        self.regs.push(y);
        self.apply(program, image, rest, 1, after)
    }

    /// A `translate` handler's resumption called with `y`:
    /// `x => translate m (rest (reply o x))`.
    fn resume_translate(
        &mut self,
        program: &Program,
        image: &Image,
        t: &TranslateResume,
        y: Value,
        ret: Ret,
    ) -> Result<Pending> {
        let Handler::Translate { reply, .. } = &*t.resume.handler else {
            unreachable!("a translate's resumption")
        };
        let after = Ret::Eff(Box::new(EffRet {
            handler: t.resume.handler.clone(),
            pending: t.resume.pending.clone(),
            state: Value::Erased,
            ret,
        }));
        let then = Ret::Then(Box::new((t.resume.rest.clone(), after)));
        self.regs.extend([t.op.clone(), y]);
        self.apply(program, image, reply.clone(), 2, then)
    }

    /// A state-passing handler's clause returned `v` for the operation
    /// whose resumption is `resume`: a jump `v′ s′` goes on with the loop
    /// from `rest v′` with state `s′`, on no new frame; anything else is the
    /// handler's result.
    fn state_step(
        &mut self,
        program: &Program,
        image: &Image,
        v: Value,
        resume: Rc<Fun>,
        ret: Ret,
    ) -> Result<Pending> {
        match state_step(&mut self.counts, v, resume) {
            StateStep::Value(v) => Ok(Some((v, ret))),
            StateStep::Jump {
                handler,
                rest,
                pending,
                y,
                state,
                jumped,
            } => {
                let after = Ret::Eff(Box::new(EffRet {
                    handler,
                    pending,
                    state,
                    ret,
                }));
                self.regs.push(y);
                let pending = self.apply(program, image, rest, 1, after);
                // As before this was shared: the jump dropped last.
                drop(jumped);
                pending
            }
        }
    }
}

/// Runs until a value reaches the host: first delivers `pending`, then
/// runs the top frame.
fn run(program: &Program, image: &Image, st: &mut State, mut pending: Pending) -> Result<Value> {
    let s = &program.shapes;
    'outer: loop {
        if let Some((v, ret)) = pending.take() {
            match ret {
                Ret::Reg(r) => st.regs[r as usize] = v,
                Ret::Host => return Ok(v),
                Ret::Const { g, to } => {
                    st.globals[g as usize] = Some(v.clone());
                    st.regs[to as usize] = v;
                }
                Ret::ConstHost(g) => {
                    st.globals[g as usize] = Some(v.clone());
                    return Ok(v);
                }
                Ret::Apply(rest) => {
                    let (args, ret) = *rest;
                    let n = st.put_args(args);
                    pending = st.apply(program, image, v, n, ret)?;
                    continue;
                }
                Ret::Fold(fold) => {
                    pending = st.fold_step(program, image, v, *fold)?;
                    continue;
                }
                Ret::Eff(e) => {
                    let EffRet {
                        handler,
                        pending: after,
                        state,
                        ret,
                    } = *e;
                    pending = st.eff_run(program, image, v, after, handler, state, ret)?;
                    continue;
                }
                Ret::Then(then) => {
                    let (f, ret) = *then;
                    st.regs.push(v);
                    pending = st.apply(program, image, f, 1, ret)?;
                    continue;
                }
                Ret::Inject(inject) => {
                    let (k, ret) = *inject;
                    pending = Some((cells::call(s, v, k), ret));
                    continue;
                }
                Ret::Step(step) => {
                    let (resume, ret) = *step;
                    pending = st.state_step(program, image, v, resume, ret)?;
                    continue;
                }
            }
        }
        let top = st.frames.last().expect("a frame to run");
        let top_code = top.code;
        let code = &image.codes[top.code as usize];
        let base = top.base as usize;
        let mut pc = top.pc as usize;
        macro_rules! reg {
            ($r:expr) => {
                st.regs[base + $r as usize]
            };
        }
        macro_rules! ops {
            ($o:expr) => {
                &code.ops[$o.start as usize..($o.start + $o.len) as usize]
            };
        }
        // Saves the position, before the frame calls something.
        macro_rules! save {
            () => {
                st.frames.last_mut().expect("a frame").pc = pc as u32
            };
        }
        // An operand: moved out if it's marked `MOVE`, otherwise copied.
        macro_rules! get {
            ($r:expr) => {{
                let r = $r;
                if r & MOVE != 0 {
                    std::mem::take(&mut st.regs[base + (r & !MOVE) as usize])
                } else {
                    st.regs[base + r as usize].clone()
                }
            }};
        }
        loop {
            let instr = code.instrs[pc];
            pc += 1;
            st.executed += 1;
            match instr {
                Instr::Move { dst, src } => {
                    let v = reg!(src).clone();
                    reg!(dst) = v;
                }
                Instr::Const { dst, k } => reg!(dst) = image.pool[k as usize].clone(),
                Instr::Captured { dst, i } => {
                    let v = match st.frames.last().and_then(|f| f.env.as_deref()) {
                        Some(Fun::Closure { captures, .. }) => captures[i as usize].clone(),
                        _ => panic!("internal error: a capture outside a closure"),
                    };
                    reg!(dst) = v;
                }
                Instr::Global { dst, g } => {
                    if let Some(v) = &st.globals[g as usize] {
                        let v = v.clone();
                        reg!(dst) = v;
                        continue;
                    }
                    if let GlobalKind::Constant { .. } = program.globals[g as usize].kind {
                        save!();
                        let code = image.global_code[g as usize].expect("a constant has code");
                        let to = u32::try_from(base + dst as usize).expect("registers fit");
                        let ret = Ret::Const { g, to };
                        if image.data[g as usize] {
                            st.push_uncounted(image, code, ret);
                        } else {
                            st.push(image, code, 0, None, ret)?;
                        }
                        continue 'outer;
                    }
                    let v = st.function_value(program, g);
                    reg!(dst) = v;
                }
                Instr::Call { dst, g, args } => {
                    crate::apply_sites::hit_site(top_code, pc - 1);
                    save!();
                    st.enter_frame()?;
                    let callee = image.global_code[g as usize].expect("a function has code");
                    let lends = &image.codes[callee as usize];
                    let new_base = st.regs.len();
                    for (j, r) in ops!(args).iter().enumerate() {
                        let v = if *r & MOVE == 0 && lends.borrows(j) {
                            lend(&reg!(*r))
                        } else {
                            get!(*r)
                        };
                        st.regs.push(v);
                    }
                    grow_regs(
                        &mut st.regs,
                        new_base + image.codes[callee as usize].regs as usize,
                    );
                    st.frames.push(Frame {
                        code: callee,
                        pc: 0,
                        base: u32::try_from(new_base).expect("registers fit"),
                        env: None,
                        ret: Ret::Reg(u32::try_from(base + dst as usize).expect("fits")),
                    });
                    st.profile_entered(image, false);
                    continue 'outer;
                }
                Instr::TailCall { g, args } => {
                    crate::apply_sites::hit_site(top_code, pc - 1);
                    let callee = image.global_code[g as usize].expect("a function has code");
                    let lends = &image.codes[callee as usize];
                    for (j, r) in ops!(args).iter().enumerate() {
                        let v = if *r & MOVE == 0 && lends.borrows(j) {
                            lend(&reg!(*r))
                        } else {
                            get!(*r)
                        };
                        st.scratch.push(v);
                    }
                    // Where the frame stopped, if out of steps (for its
                    // lent arguments, `release_failed`).
                    save!();
                    st.replace(image, callee, None)?;
                    continue 'outer;
                }
                Instr::Prim {
                    dst,
                    op: PrimOp::Effect(op),
                    args,
                } => {
                    save!();
                    for r in ops!(args) {
                        let v = get!(*r);
                        st.regs.push(v);
                    }
                    let to = u32::try_from(base + dst as usize).expect("fits");
                    pending = st.effect(program, image, op, args.len as usize, Ret::Reg(to))?;
                    continue 'outer;
                }
                Instr::TailPrim {
                    op: PrimOp::Effect(op),
                    args,
                } => {
                    for r in ops!(args) {
                        let v = get!(*r);
                        st.scratch.push(v);
                    }
                    let frame = st.frames.pop().expect("a frame");
                    release(&mut st.regs, base);
                    st.regs.append(&mut st.scratch);
                    pending = st.effect(program, image, op, args.len as usize, frame.ret)?;
                    continue 'outer;
                }
                Instr::TailPrim { op, .. } => {
                    panic!("internal error: a tail `{}`", op.name())
                }
                Instr::Prim {
                    dst,
                    op: PrimOp::Tick,
                    ..
                } => {
                    // As the runner does on a recursion request: refused
                    // at the limit (the run then ends as out of ticks), else
                    // counted, and a new stretch of steps begins.
                    if !st.ticks.take() {
                        save!();
                        return Err(ResourceError::Work);
                    }
                    st.steps = 0;
                    reg!(dst) = Value::Tag(s.unit);
                }
                Instr::Prim {
                    op: PrimOp::Hole(HoleOp::Fill),
                    args,
                    ..
                } => {
                    let o = ops!(args);
                    let value = reg!(o[2]).clone();
                    prims::fill_hole(&reg!(o[0]), &reg!(o[1]), value);
                }
                Instr::Prim { dst, op, args } => {
                    let o = ops!(args);
                    if let (PrimOp::Text(native), Some(profiler)) = (op, &mut st.profile) {
                        profiler.native(native);
                    }
                    if op == PrimOp::Text(TextNative::TextFold) {
                        save!();
                        // `Text.fold text initial f`.
                        let t = reg!(o[0]).clone();
                        let (z, f) = (reg!(o[1]).clone(), reg!(o[2]).clone());
                        let to = u32::try_from(base + dst as usize).expect("fits");
                        pending = st.fold_start(program, image, f, z, &t, Ret::Reg(to))?;
                        continue 'outer;
                    }
                    // Moved in, so read before anything borrows them; an
                    // array operation has no number cost.
                    if op.consumes() {
                        let owned: SmallVec<[Value; 4]> = o.iter().map(|r| get!(*r)).collect();
                        reg!(dst) = prims::eval_owned(s, op, owned, top_code);
                        continue;
                    }
                    // As much work as the definition's loop, charged first, so
                    // that a huge count runs out of steps as the definition
                    // would rather than asking for the memory.
                    if let PrimOp::Array(ArrayNative::Replicate) = op {
                        save!();
                        st.charge_replicate(prims::replicate_cost(&reg!(o[0])))?;
                    }
                    if let PrimOp::Bytes(BytesNative::Pbkdf2HmacSha256) = op {
                        save!();
                        st.charge(crate::crypto::steps(&reg!(o[2])))?;
                    }
                    if let PrimOp::Text(TextNative::TextRepeat) = op {
                        save!();
                        st.charge(prims::text_repeat_cost(&reg!(o[0]), &reg!(o[1]))?)?;
                    }
                    if let PrimOp::Text(
                        TextNative::TextAppend | TextNative::TextJoin | TextNative::TextConcat,
                    ) = op
                    {
                        let refs: SmallVec<[&Value; 4]> =
                            o.iter().map(|r| &st.regs[base + *r as usize]).collect();
                        let cost = prims::text_build_cost(s, op, &refs, st.limits.number_words);
                        drop(refs);
                        if cost != Ok(0) {
                            save!();
                            st.charge(cost?)?;
                        }
                    }
                    if let PrimOp::Bytes(_) = op {
                        let refs: SmallVec<[&Value; 4]> =
                            o.iter().map(|r| &st.regs[base + *r as usize]).collect();
                        let cost = prims::bytes_build_cost(s, op, &refs, st.limits.number_words);
                        drop(refs);
                        if cost != Ok(0) {
                            save!();
                            let code = st.frames.last().map(|f| f.code);
                            st.charge_bytes(cost, code)?;
                        }
                    }
                    if st.limits.number_words {
                        let refs: SmallVec<[&Value; 4]> =
                            o.iter().map(|r| &st.regs[base + *r as usize]).collect();
                        let cost = st.number_cost(op, &refs);
                        drop(refs);
                        if cost > 0 {
                            save!();
                            st.charge(cost)?;
                        }
                    }
                    let v = match o {
                        [a] => prims::eval(s, op, &[&reg!(*a)]),
                        [a, b] => prims::eval(s, op, &[&reg!(*a), &reg!(*b)]),
                        [a, b, c] => prims::eval(s, op, &[&reg!(*a), &reg!(*b), &reg!(*c)]),
                        _ => {
                            let refs: Vec<&Value> =
                                o.iter().map(|r| &st.regs[base + *r as usize]).collect();
                            prims::eval(s, op, &refs)
                        }
                    };
                    reg!(dst) = v;
                }
                Instr::Pap { dst, g, args } => {
                    let held =
                        crate::value::PapArgs::from_exact(ops!(args).iter().map(|r| get!(*r)));
                    let head = st.function_value(program, g);
                    reg!(dst) = Value::Fun(new_fun(Fun::Pap { head, args: held }));
                }
                Instr::Apply { dst, f, args } => {
                    crate::apply_sites::hit_apply(top_code, pc - 1);
                    save!();
                    let fv = get!(f);
                    let to = u32::try_from(base + dst as usize).expect("fits");
                    // A closure or a global function given exactly the
                    // arguments it takes: its frame is pushed directly.
                    if let Some((callee, env)) = exact(program, image, &fv, args.len) {
                        st.enter_frame()?;
                        let new_base = st.regs.len();
                        for r in ops!(args) {
                            let v = get!(*r);
                            st.regs.push(v);
                        }
                        grow_regs(
                            &mut st.regs,
                            new_base + image.codes[callee as usize].regs as usize,
                        );
                        st.frames.push(Frame {
                            code: callee,
                            pc: 0,
                            base: u32::try_from(new_base).expect("registers fit"),
                            env,
                            ret: Ret::Reg(to),
                        });
                        st.profile_entered(image, false);
                        continue 'outer;
                    }
                    for r in ops!(args) {
                        let v = get!(*r);
                        st.regs.push(v);
                    }
                    pending =
                        st.apply_program(program, image, fv, args.len as usize, Ret::Reg(to))?;
                    continue 'outer;
                }
                Instr::TailApply { f, args } => {
                    crate::apply_sites::hit_apply(top_code, pc - 1);
                    let fv = get!(f);
                    if let Some((callee, env)) = exact(program, image, &fv, args.len) {
                        for r in ops!(args) {
                            let v = get!(*r);
                            st.scratch.push(v);
                        }
                        // As `TailCall`'s.
                        save!();
                        st.replace(image, callee, env)?;
                        continue 'outer;
                    }
                    for r in ops!(args) {
                        let v = get!(*r);
                        st.scratch.push(v);
                    }
                    let frame = st.frames.pop().expect("a frame");
                    release(&mut st.regs, base);
                    st.regs.append(&mut st.scratch);
                    pending = st.apply_program(program, image, fv, args.len as usize, frame.ret)?;
                    continue 'outer;
                }
                Instr::Closure { dst, lambda, args } => {
                    crate::apply_sites::hit_site(top_code, pc - 1);
                    let captures =
                        crate::value::Captures::from_exact(ops!(args).iter().map(|r| get!(*r)));
                    reg!(dst) = Value::Fun(new_fun(Fun::Closure { lambda, captures }));
                }
                Instr::StaticClosure { dst, lambda } => {
                    let slot = &mut st.statics[lambda as usize];
                    let v = slot.get_or_insert_with(|| {
                        Value::Fun(new_fun(Fun::Closure {
                            lambda,
                            captures: crate::value::Captures::none(),
                        }))
                    });
                    reg!(dst) = v.clone();
                }
                Instr::Ctor { dst, tag, args } => {
                    let (tag, enum_mask) = crate::value_census::split_tag(tag);
                    let fields: Rc<[Value]> = ops!(args).iter().map(|r| get!(*r)).collect();
                    crate::value_census::stored_cell(enum_mask, &fields, false);
                    crate::alloc_trace::alloc(tag, &fields);
                    reg!(dst) = Value::Data(tag, Fields(fields));
                }
                Instr::CtorReuse {
                    dst,
                    tag,
                    args,
                    token,
                } => {
                    let o = ops!(args);
                    let (tag, enum_mask) = crate::value_census::split_tag(tag);
                    let v = match std::mem::take(&mut reg!(token)) {
                        Value::Data(_, mut cell) if cell.len() == o.len() && unique(&cell.0) => {
                            for (i, r) in o.iter().enumerate() {
                                let v = get!(*r);
                                Rc::get_mut(&mut cell.0).expect("unique")[i] = v;
                            }
                            crate::value_census::stored_cell(enum_mask, &cell.0, true);
                            crate::alloc_trace::reuse(tag, &cell.0);
                            Value::Data(tag, cell)
                        }
                        _ => {
                            let fields: Rc<[Value]> = o.iter().map(|r| get!(*r)).collect();
                            crate::value_census::stored_cell(enum_mask, &fields, false);
                            crate::alloc_trace::alloc(tag, &fields);
                            Value::Data(tag, Fields(fields))
                        }
                    };
                    reg!(dst) = v;
                }
                Instr::Take { dst, src } => {
                    let v = std::mem::take(&mut reg!(src));
                    reg!(dst) = v;
                }
                Instr::Drop { reg } => reg!(reg) = Value::Erased,
                Instr::Unpack { src, fields, token } => {
                    let pairs = ops!(fields);
                    let Value::Data(tag, mut cell) = std::mem::take(&mut reg!(src)) else {
                        panic!("internal error: unpacking a value that isn't a constructor")
                    };
                    if let Some(slice) = Rc::get_mut(&mut cell.0) {
                        for p in pairs.as_chunks::<2>().0 {
                            let field = std::mem::take(&mut slice[p[0] as usize]);
                            if p[1] != NO_REG {
                                st.regs[base + p[1] as usize] = field;
                            }
                        }
                        if token != NO_REG {
                            // Empty the cell: what the arm doesn't use is
                            // freed now.
                            for v in slice.iter_mut() {
                                v.erase();
                            }
                            reg!(token) = Value::Data(tag, cell);
                        }
                    } else {
                        for p in pairs.as_chunks::<2>().0 {
                            if p[1] != NO_REG {
                                st.regs[base + p[1] as usize] = cell[p[0] as usize].clone();
                            }
                        }
                        if token != NO_REG {
                            reg!(token) = Value::Erased;
                        }
                    }
                }
                Instr::DropReuse { src, token, size } => {
                    let v = match std::mem::take(&mut reg!(src)) {
                        Value::Data(tag, mut cell)
                            if cell.len() == size as usize && unique(&cell.0) =>
                        {
                            for v in Rc::get_mut(&mut cell.0).expect("unique").iter_mut() {
                                *v = Value::Erased;
                            }
                            Value::Data(tag, cell)
                        }
                        _ => Value::Erased,
                    };
                    reg!(token) = v;
                }
                Instr::Switch { src, table } => {
                    let tag = reg!(src).tag().expect("a constructor");
                    pc = code.tables[table as usize][tag as usize] as usize;
                }
                Instr::Field { dst, src, i } => {
                    let v = match &reg!(src) {
                        Value::Data(_, fields) => fields[i as usize].clone(),
                        other => panic!("internal error: field {i} of {other:?}"),
                    };
                    reg!(dst) = v;
                }
                Instr::NatCase { src, zero } => {
                    if let Value::Nat(0) = reg!(src) {
                        pc = zero as usize;
                    }
                }
                Instr::NatPred { dst, src } => {
                    let v = match &reg!(src) {
                        Value::Nat(n) => Value::Nat(n - 1),
                        other => Value::nat(other.to_biguint() - 1u32),
                    };
                    reg!(dst) = v;
                }
                Instr::IntCase { src, neg } => {
                    let negative = match &reg!(src) {
                        Value::Int(i) => *i < 0,
                        Value::BigInt(i) => i.sign() == num_bigint::Sign::Minus,
                        other => panic!("internal error: an `Int` match on {other:?}"),
                    };
                    if negative {
                        pc = neg as usize;
                    }
                }
                Instr::IntOfNat { dst, src } => {
                    let v = prims::int_to_nat(&reg!(src));
                    reg!(dst) = v;
                }
                Instr::IntNegSucc { dst, src } => {
                    let v = prims::int_neg_succ(&reg!(src));
                    reg!(dst) = v;
                }
                Instr::TextChars { dst, src } => {
                    let v = prims::chars(s, prims::text_of(&reg!(src)));
                    reg!(dst) = v;
                }
                Instr::NumSwitch { src, table } => {
                    pc = prims::num_switch(&code.num_tables[table as usize], &reg!(src)) as usize;
                }
                Instr::JumpIfFalse { cond, target } => match reg!(cond).tag() {
                    Some(t) if t == s.true_ => {}
                    Some(t) if t == s.false_ => pc = target as usize,
                    _ => panic!("internal error: `if` on {:?}", reg!(cond)),
                },
                Instr::Test { op, args, target } => {
                    use crate::natives::IntNative;
                    use stitchwort_core::native::Native;
                    let o = ops!(args);
                    // Numbers that fit a word are compared here; anything
                    // else as the native computes it.
                    let fast = match o {
                        [a, b] => match (op, &reg!(*a), &reg!(*b)) {
                            (PrimOp::Nat(Native::Leq), Value::Nat(x), Value::Nat(y)) => {
                                Some(x <= y)
                            }
                            (PrimOp::Nat(Native::EqNat), Value::Nat(x), Value::Nat(y)) => {
                                Some(x == y)
                            }
                            (PrimOp::IntEqual, Value::Int(x), Value::Int(y)) => Some(x == y),
                            (PrimOp::Int(IntNative::IntLess), Value::Int(x), Value::Int(y)) => {
                                Some(x < y)
                            }
                            (PrimOp::Int(IntNative::IntLeq), Value::Int(x), Value::Int(y)) => {
                                Some(x <= y)
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    let holds = match fast {
                        Some(holds) => holds,
                        None => {
                            if st.limits.number_words {
                                let refs: SmallVec<[&Value; 4]> =
                                    o.iter().map(|r| &st.regs[base + *r as usize]).collect();
                                let cost = st.number_cost(op, &refs);
                                drop(refs);
                                if cost > 0 {
                                    save!();
                                    st.charge(cost)?;
                                }
                            }
                            let refs: Vec<&Value> =
                                o.iter().map(|r| &st.regs[base + *r as usize]).collect();
                            match prims::eval(s, op, &refs).tag() {
                                Some(t) if t == s.true_ => true,
                                Some(t) if t == s.false_ => false,
                                other => panic!("internal error: a test made {other:?}"),
                            }
                        }
                    };
                    if !holds {
                        pc = target as usize;
                    }
                }
                Instr::Jump { target } => pc = target as usize,
                Instr::Return { src } => {
                    let v = std::mem::take(&mut reg!(src));
                    let frame = st.frames.pop().expect("a frame");
                    release(&mut st.regs, base);
                    pending = Some((v, frame.ret));
                    continue 'outer;
                }
                // An open goal's constant, or a branch the kernel found
                // impossible, which only a false goal's erased proof reaches.
                Instr::Unreachable => {
                    save!();
                    st.reached = st.frames.last().map(|f| f.code);
                    return Err(ResourceError::Unreachable);
                }
                Instr::Peek { dst, src, i } => {
                    still_owned(&reg!(src));
                    let v = match &reg!(src) {
                        Value::Data(_, fields) => lend(&fields[i as usize]),
                        other => panic!("internal error: field {i} of {other:?}"),
                    };
                    let old = std::mem::replace(&mut reg!(dst), v);
                    if dst == src {
                        forget(old);
                    }
                }
                Instr::Lend { dst, src } => {
                    let v = lend(&reg!(src));
                    reg!(dst) = v;
                }
                Instr::Forget { reg } => forget(std::mem::take(&mut reg!(reg))),
                Instr::Own { reg } => {
                    still_owned(&reg!(reg));
                    if let Value::Data(_, fields) = &reg!(reg) {
                        crate::alloc_trace::inc(&fields.0);
                    }
                }
            }
        }
    }
}

/// The machine's copy of a lent value (`crate::borrow`). Native code holds
/// the value without a count, so the copy's count is left out of the
/// allocation trace: the machine's counts are native code's plus one per
/// live lent copy, and both make the same uniqueness decisions, since a
/// value is lent only while its owner holds it too.
#[inline]
fn lend(v: &Value) -> Value {
    crate::alloc_trace::quietly(|| v.clone())
}

/// Drops the machine's copy of a lent value, where native code stops
/// holding it. The owner must still hold the value: if the copy were the
/// last reference, native code would have freed the value while it was
/// lent.
#[inline]
fn forget(v: Value) {
    still_owned(&v);
    crate::alloc_trace::quietly(|| drop(v));
}

/// Checks that a lent copy is not the last reference: its owner, further
/// down the stack, still holds the value. Where native code would read,
/// count or free memory already freed, the machine panics here instead.
fn still_owned(v: &Value) {
    let references = match v {
        Value::Data(_, fields) => Rc::strong_count(&fields.0),
        Value::Fun(f) => Rc::strong_count(f),
        Value::Delay(d) => Rc::strong_count(d),
        Value::Array(a) => Rc::strong_count(a),
        Value::BigNat(n) => Rc::strong_count(n),
        Value::BigInt(i) => Rc::strong_count(i),
        Value::Text(t) => t.references(),
        Value::Bytes(b) => b.references(),
        _ => usize::MAX,
    };
    assert!(
        references > 1,
        "internal error: a borrowed value outlived its owner"
    );
}

/// Extends the registers to `len` for a new frame's window. Their capacity
/// is always a power of two, so the register stack's size at the peak
/// depends only on the most registers the run needs at once. Left to
/// `Vec`'s doubling, the capacities would be the first frame's size times
/// powers of two, so a change to `main`'s register count alone could move a
/// deep recursion over a doubling: with a 14-register `main`, AoC 2021 day
/// 15's deepest point (about 120,000 registers) took 229,376 (14 * 2^14) of
/// 24 bytes each, 2.4 MB more than the 131,072 it needs (SW-7268).
#[inline]
fn grow_regs(regs: &mut Vec<Value>, len: usize) {
    if len > regs.capacity() {
        regs.reserve_exact(len.next_power_of_two() - regs.len());
    }
    regs.resize(len, Value::Erased);
}

/// Drops the registers from `base` on (a frame's, when it ends). Most hold
/// nothing that needs freeing (moved out, or a number or a tag), so those
/// are checked inline rather than each going through `Value`'s drop.
#[inline]
fn release(regs: &mut Vec<Value>, base: usize) {
    while regs.len() > base {
        let v = regs.pop().expect("a register");
        if v.owns() {
            drop(v);
        } else {
            std::mem::forget(v);
        }
    }
}

/// Whether this is the only reference to the cell, so that it can be
/// changed in place. (No `Weak` is ever made to a runtime value, so the weak
/// count is 0 here; native code relies on that and tests only the strong count.)
#[inline]
fn unique(cell: &Rc<[Value]>) -> bool {
    Rc::strong_count(cell) == 1 && Rc::weak_count(cell) == 0
}

/// The code to run for `f` applied to exactly `n` arguments, and its
/// closure, if `f` is a closure or a global function (not a native) that
/// takes `n`.
#[inline]
fn exact(program: &Program, image: &Image, f: &Value, n: u32) -> Option<(u32, Option<Rc<Fun>>)> {
    let Value::Fun(fun) = f else { return None };
    match &**fun {
        Fun::Closure { lambda, .. } if program.lambdas[*lambda as usize].params == n => {
            Some((image.lambda_code[*lambda as usize], Some(fun.clone())))
        }
        Fun::Global(g) => match &program.globals[*g as usize].kind {
            GlobalKind::Function { params, .. } if *params == n => Some((
                image.global_code[*g as usize].expect("a function has code"),
                None,
            )),
            _ => None,
        },
        _ => None,
    }
}
