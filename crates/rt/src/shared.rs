//! What the machine and native code's runtime share, outside the machine's
//! module (stage NO6 of docs/proposals/native-only.md): the limits, a
//! number switch's table, the arity of a function value, and the depth
//! note. An executable built with `--native` links these and none of
//! [`crate::machine`], [`crate::code`] or [`crate::codec`].

use std::rc::Rc;

use num_bigint::BigUint;
use stitchwort_core::Limits as CoreLimits;

use crate::ir::Program;
use crate::value::{Fun, Value};

/// A run's ticks (docs/proposals/partial.md §7.4.3): one per recursive
/// call of partial code, whether the runner answers it (a recursion
/// request) or the code makes it itself (`%tick()`, [`crate::direct`]).
/// Kept by the executor, so that both kinds add up to one count. Native
/// code takes a tick the limit allows inline, at the offsets
/// [`Ticks::COUNT_AT`] and [`Ticks::MAX_AT`], and calls the runtime only to
/// refuse one.
#[derive(Clone, Copy, Debug)]
pub struct Ticks {
    pub count: u64,
    /// A limit of `n` allows exactly `n` ticks; no limit is `u64::MAX`
    /// (a count that can't be reached), so that the check is one compare.
    pub max: u64,
    /// Set when a tick was refused: the run ends as out of ticks
    /// (inconclusive), whatever error the executor stopped with.
    pub out: bool,
}

impl Default for Ticks {
    fn default() -> Ticks {
        Ticks {
            count: 0,
            max: u64::MAX,
            out: false,
        }
    }
}

impl Ticks {
    pub const COUNT_AT: i32 = std::mem::offset_of!(Ticks, count) as i32;
    pub const MAX_AT: i32 = std::mem::offset_of!(Ticks, max) as i32;

    /// Takes the next tick: false, with [`Ticks::out`] set, if the limit
    /// doesn't allow it.
    pub fn take(&mut self) -> bool {
        if self.count >= self.max {
            self.out = true;
            return false;
        }
        self.count += 1;
        true
    }
}

/// How much a run may use.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Frames entered (calls) between two operations or ticks.
    pub steps: u64,
    /// Frames pending at once: how deeply a program may recurse.
    pub frames: usize,
    /// The ceiling on the frames native code may have pending, for a
    /// program whose widest frame is small enough
    /// ([`Limits::for_native`]; `stitchwort_core::budget::Limits::native_frames`).
    /// The machine ignores it.
    pub native_frames: usize,
    /// Whether an operation on a big number (one past a machine word) also
    /// costs a step per word it works through ([`crate::prims::number_cost`]),
    /// and building a text costs a step per eight characters
    /// ([`crate::prims::text_build_cost`]), so that the steps bound their
    /// time and memory too. The machine and native code count these the
    /// same, and only the counterexample search asks for them
    /// (SW-907): there a random number at a word's edge, used as a count of
    /// doublings or an exponent, makes numbers of gigabytes in a few steps.
    /// Otherwise a step is a frame entered, counted the same on the machine
    /// and in native code.
    pub number_words: bool,
}

impl Limits {
    /// The reference evaluator's limits: its work limit as steps, and its
    /// frame limit.
    ///
    /// `STITCHWORT_NATIVE_FRAMES=N` lowers the native ceiling to at most `N`
    /// frames, never raises it. A native frame is hundreds of bytes of real
    /// stack, so running a native program out of frames at the default
    /// ceiling touches gigabytes (about 6 GB at 16 million): a test of that
    /// report sets this to run out at a depth that is cheap to reach.
    pub fn from_core(limits: CoreLimits) -> Limits {
        let lowered = Self::frames_asked_for();
        Limits {
            steps: limits.work,
            frames: limits.frames,
            native_frames: lowered.map_or(limits.native_frames, |n| n.min(limits.native_frames)),
            number_words: false,
        }
    }

    /// What `STITCHWORT_NATIVE_FRAMES` asks for, if it is set to a number.
    fn frames_asked_for() -> Option<usize> {
        std::env::var("STITCHWORT_NATIVE_FRAMES")
            .ok()
            .and_then(|n| n.parse::<usize>().ok())
    }

    /// A built program's limits ([`Limits::for_native`] already applied,
    /// when it was built) for this run of it: `STITCHWORT_NATIVE_FRAMES=N`
    /// lowers the depth limit to at most `N` frames, as it does for
    /// `stitchwort run`, and never raises it, since the stack was sized for
    /// the limit built in. So a service in a container with little memory
    /// can be told to stop with `E-RESOURCE`, naming the recursion, before
    /// the system kills it for the stack it touched.
    pub fn lowered_for_this_run(self) -> Limits {
        match Self::frames_asked_for() {
            Some(asked) => Limits {
                frames: self.frames.min(asked),
                native_frames: self.native_frames.min(asked),
                ..self
            },
            None => self,
        }
    }

    /// These limits for a native run of code whose frames are at most
    /// `max_frame` bytes: `frames` becomes the native depth limit,
    /// [`native_abi::native_frame_limit`]. Fixed by the program and the
    /// build alone, so a run fails at the same depth every time.
    pub fn for_native(self, max_frame: usize) -> Limits {
        Limits {
            frames: crate::native_abi::native_frame_limit(self.native_frames, max_frame),
            ..self
        }
    }
}

impl Default for Limits {
    fn default() -> Limits {
        Limits::from_core(CoreLimits::default())
    }
}

/// A number switch's targets (the machine's `NumSwitch`, and native code's
/// through `Tables::num_tables`).
#[derive(Debug)]
pub struct NumTable {
    pub small: Vec<(u64, u32)>,
    pub big: Vec<(BigUint, u32)>,
    pub default: u32,
}

/// How many arguments a program's globals and lambdas take: the program's
/// own ([`Program`]), or its outline in an executable built with `--native`
/// (`crate::linked::Outline`).
pub(crate) trait Arities {
    /// How many runtime arguments a call of global `g` passes.
    fn global_params(&self, g: u32) -> u32;
    /// How many arguments lambda `lambda` takes.
    fn lambda_params(&self, lambda: u32) -> u32;
}

impl Arities for Program {
    #[inline]
    fn global_params(&self, g: u32) -> u32 {
        self.globals[g as usize].kind.params()
    }

    #[inline]
    fn lambda_params(&self, lambda: u32) -> u32 {
        self.lambdas[lambda as usize].params
    }
}

/// The arity of a function value that isn't a partial application.
pub(crate) fn arity(program: &impl Arities, head: &Value) -> usize {
    let Value::Fun(fun) = head else {
        unreachable!("a function")
    };
    match &**fun {
        Fun::Global(g) => program.global_params(*g) as usize,
        Fun::Closure { lambda, .. } => program.lambda_params(*lambda) as usize,
        Fun::DoneK
        | Fun::Resume(..)
        | Fun::StateRun(_)
        | Fun::StateK(_)
        | Fun::DelayK(_)
        | Fun::TranslateK(_) => 1,
        Fun::JumpK => 2,
        Fun::Jumped(..) => panic!("internal error: a jump applied"),
        Fun::Pap { .. } => unreachable!("a partial application's head"),
    }
}

/// How many of `codes` (the pending frames' bodies, one each) each body
/// has. Shared with native code's executor, which counts the frames that
/// left with the error (stage NO5 of docs/proposals/native-only.md).
pub(crate) fn deepest(codes: impl IntoIterator<Item = u32>) -> Vec<(u32, usize)> {
    let mut counts: stitchwort_core::collections::HashMap<u32, usize> = Default::default();
    for code in codes {
        *counts.entry(code).or_insert(0) += 1;
    }
    counts.into_iter().collect()
}

/// What the depth note calls body `code`: the global whose body it is
/// (`global_code`, by global, and `name`), the entry (`entry_code`), or an
/// anonymous function.
pub(crate) fn body_name<'a>(
    global_code: &[Option<u32>],
    entry_code: u32,
    name: impl Fn(usize) -> &'a Rc<str>,
    code: u32,
) -> String {
    if let Some(g) = global_code.iter().position(|c| *c == Some(code)) {
        return source_name(name(g))
            .map_or_else(|| "an anonymous function".to_string(), |n| format!("`{n}`"));
    }
    if code == entry_code {
        return "the program's entry".to_string();
    }
    "an anonymous function".to_string()
}

/// The name a global's source has, for messages: [`user_name`], or `None`
/// for a lambda it lifted to a global (`Main.f.λ12`), which the source
/// doesn't name.
pub(crate) fn source_name(name: &str) -> Option<String> {
    let name = user_name(name);
    let lifted = name.rsplit_once(".λ");
    match lifted {
        Some((_, n)) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => None,
        _ => Some(name),
    }
}

/// The name the user wrote for the compiled function `name`: without the
/// marks the compiler's passes put on their copies (`go[cells#1]`,
/// `Std.List.map[empty][7]`, and any later mark in brackets) and without the
/// names of the helpers the elaborator lifts out of a definition
/// (`f.%match1`, `f.%step`). No name a program can write has a bracket or a
/// `%`, so nothing of the user's is cut. Derived instances and their
/// functions (`T.%instOrd`) stay, having no other name.
pub fn user_name(name: &str) -> String {
    let mut out = match name.find('[') {
        Some(at) if at > 0 => name[..at].to_string(),
        _ => name.to_string(),
    };
    // A direct twin of a partial group's code (`crate::direct`), and its
    // entry: named by the member, `Main.f` for
    // `Main.f.description[direct]`, and for the arm of group body
    // `Main.f.body` for `g`'s requests, `Main.f.body.g.request[direct]`.
    if name.contains(crate::direct::MARK) || name.contains("[run]") {
        if let Some((group, member)) = out.split_once(".body.") {
            let member = member.strip_suffix(".request").unwrap_or(member);
            out = match group.rsplit_once('.') {
                Some((namespace, _)) => format!("{namespace}.{member}"),
                None => member.to_string(),
            };
        } else if let Some(at) = out.find(".description") {
            out.truncate(at);
        } else if let Some(member) = out.strip_suffix(".body") {
            out.truncate(member.len());
        }
    }
    while let Some((owner, last)) = out.rsplit_once(".%") {
        // `%m1%size` is helper 1 of `size`, made for a nested type.
        if let Some((index, what)) = last.split_once('%')
            && let Some(index) = index.strip_prefix('m')
            && index.bytes().all(|b| b.is_ascii_digit())
        {
            out = format!("{owner}.{what}");
            continue;
        }
        let kind = last.trim_end_matches(|c: char| c.is_ascii_digit());
        let helper = matches!(
            kind,
            "match" | "if" | "step" | "go" | "body" | "irrel" | "unfoldStep"
        ) || kind.starts_with("copy");
        if !helper {
            break;
        }
        out.truncate(owner.len());
    }
    out
}

/// The global whose body `code` is (`global_code`, by global), a copy
/// taking a reuse token counted as its original (`folds`).
pub(crate) fn global_of_code(
    global_code: &[Option<u32>],
    folds: &stitchwort_core::collections::HashMap<u32, u32>,
    code: u32,
) -> Option<usize> {
    let code = folds.get(&code).copied().unwrap_or(code);
    global_code.iter().position(|c| *c == Some(code))
}

/// The depth note for `deepest` ([`deepest`]): the three names with the
/// most frames, most first, each named with `name` ([`body_name`]), a
/// copy taking a reuse token counted as its original (`folds`, from a
/// copy's code to its original's): `Machine::depth_report`, and native
/// code's.
pub(crate) fn depth_report(
    deepest: &[(u32, usize)],
    folds: &stitchwort_core::collections::HashMap<u32, u32>,
    name: impl Fn(u32) -> String,
) -> Option<String> {
    let mut counts: stitchwort_core::collections::HashMap<u32, usize> = Default::default();
    for &(code, count) in deepest {
        *counts
            .entry(folds.get(&code).copied().unwrap_or(code))
            .or_insert(0) += count;
    }
    // Bodies with one name (an optimiser's copies of a function, say) are
    // one entry, ordered by the first of their bodies on a tie.
    let mut named: Vec<(String, u32, usize)> = Vec::new();
    let mut codes: Vec<(u32, usize)> = counts.into_iter().collect();
    codes.sort_unstable();
    for (code, count) in codes {
        let name = name(code);
        match named.iter_mut().find(|(n, _, _)| *n == name) {
            Some((_, _, total)) => *total += count,
            None => named.push((name, code, count)),
        }
    }
    named.sort_by_key(|&(_, code, count)| (std::cmp::Reverse(count), code));
    named.truncate(3);
    let &(_, _, most) = named.first()?;
    let parts: Vec<String> = named
        .iter()
        // Only the ones with a real share (the entry has one frame).
        .filter(|&&(_, _, count)| count * 10 >= most)
        .map(|(name, _, count)| format!("{name} ({count} frames pending)"))
        .collect();
    Some(parts.join(", "))
}

#[cfg(test)]
mod tests {
    use super::source_name;

    #[test]
    fn copies_of_one_function_are_one_entry_of_the_copy_note() {
        let names = ["`f`", "`g`", "`f`"];
        let named =
            crate::prims::copies_by_name(&[(1, (1, 30)), (0, (2, 20)), (2, (3, 15))], |c| {
                Some(names[c as usize].to_string())
            });
        assert_eq!(
            named,
            [("`f`".to_string(), (5, 35)), ("`g`".to_string(), (1, 30))]
        );
    }

    #[test]
    fn copy_numbers_and_lifted_lambdas_are_not_source_names() {
        assert_eq!(source_name("Main.count").as_deref(), Some("Main.count"));
        assert_eq!(
            source_name("Std.List.map[empty][7][cells]").as_deref(),
            Some("Std.List.map")
        );
        assert_eq!(source_name("Main.g[2][3]").as_deref(), Some("Main.g"));
        assert_eq!(source_name("Main.g[2][fields]").as_deref(), Some("Main.g"));
        assert_eq!(source_name("Main.g[fields1]").as_deref(), Some("Main.g"));
        assert_eq!(source_name("Main.f.λ12"), None);
        assert_eq!(source_name("Main.f.λ12[3]"), None);
        // Marks a later pass may add, and the elaborator's helpers.
        for name in ["Main.f[lend]", "Main.f.%step[0]", "Main.f.%match1[reuse2]"] {
            assert_eq!(source_name(name).as_deref(), Some("Main.f"), "{name}");
        }
        assert_eq!(source_name("T.%m1%size[sum]").as_deref(), Some("T.size"));
        assert_eq!(source_name("T.%instOrd").as_deref(), Some("T.%instOrd"));
        // Direct twins of partial code are named by their member.
        assert_eq!(
            source_name("Main.f.description[direct]").as_deref(),
            Some("Main.f")
        );
        assert_eq!(
            source_name("Main.f.description.λ3[direct][2]").as_deref(),
            Some("Main.f")
        );
        assert_eq!(
            source_name("Main.f.body.g.request[direct]").as_deref(),
            Some("Main.g")
        );
        assert_eq!(
            source_name("Main.f.body[direct][run]").as_deref(),
            Some("Main.f")
        );
    }
}
