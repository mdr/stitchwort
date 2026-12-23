//! The run's cell cache (`stitchwort_rt::cell_cache`) leaves nothing
//! behind: a native run that caches cells and then ends, normally, out of
//! steps, out of frames or by a failure, frees every byte it allocated;
//! and `CellCache::release`, which native code drops values with, frees each
//! kind of value once and at any depth. Its own binary, for the counting
//! allocator.

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::atomic::{AtomicIsize, Ordering};
use std::sync::{Mutex, MutexGuard};

use num_bigint::{BigInt, BigUint};
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_native::n1::{Options, compile, stack_for};
use stitchwort_rt::bytes::Bytes;
use stitchwort_rt::cell_cache::{ARITIES, CAP, CellCache, RELEASE_CAP, block_bytes};
use stitchwort_rt::host::{NoTerminal, RunError};
use stitchwort_rt::text::Text;
use stitchwort_rt::value::{Delay, Fields, Fun, Value};
use stitchwort_rt::{Limits, Program, cell_cache, lower_main, run_main_native};

/// Counts the bytes live as it passes every request to the system
/// allocator. `unsafe` because `GlobalAlloc` is an unsafe trait; sound
/// because each call is passed unchanged to `System`.
struct Counting;

static LIVE: AtomicIsize = AtomicIsize::new(0);

#[allow(unsafe_code)]
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        LIVE.fetch_add(layout.size() as isize, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as isize, Ordering::Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// Held by a test while it reads [`LIVE`], which every thread moves.
fn alone() -> MutexGuard<'static, ()> {
    static ALONE: Mutex<()> = Mutex::new(());
    ALONE.lock().unwrap_or_else(|e| e.into_inner())
}

const STACK: usize = 1024 * 1024 * 1024;

/// Builds 200 trees of 511 nodes and walks each, once whole and once down
/// one side, which drops the rest unlooked at: so the cache is filled both
/// ways and drawn on. Then ends as `ending` says.
fn source(ending: &str) -> String {
    format!(
        "import Std (Fail, IO, Nat)

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def Tree.make: Nat → Tree
  | Zero => Node Leaf Leaf
  | Succ depth => Node (Tree.make depth) (Tree.make depth)

def Tree.check: Tree → Nat
  | Leaf => 0
  | Node left right => 1 + left.check + right.check

def Tree.height: Tree → Nat
  | Leaf => 0
  | Node left _ => 1 + left.height

def checks: Nat → Nat → Nat → Nat
  | Zero, depth, total => total
  | Succ rest, depth, total => checks rest depth (total + (Tree.make depth).check + (Tree.make depth).height)

def count: Nat → Nat
  | Zero => 0
  | Succ n => 2 * count n

def main(): {{IO, Fail}} () :=
  IO.print \"${{checks 200 8 0}}\"
  {ending}
"
    )
}

fn lowered(source: &str) -> (Program, Limits) {
    let mut session = Session::for_stack(STACK);
    session.use_test_std_cache();
    session
        .load("test.sw", source)
        .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
    let main = session.main().expect("`main` has the right type");
    let program = lower_main(
        &session.elab.ev(),
        session.elab.options.limits,
        main.term(),
        main.row,
    )
    .expect("lowers");
    (program, Limits::from_core(session.elab.options.limits))
}

/// Compiles and runs `program` natively; how it ended.
fn run(program: &Program, limits: Limits) -> Result<(), String> {
    let options = Options {
        trace_refcounts: false,
        count_bodies: false,
        pc_map: false,
        number_words: false,
    };
    let image = stitchwort_rt::code::compile(program);
    let islands = compile(program, image, options).expect("compiles");
    let stack =
        stack_for(limits.frames as u64, islands.max_frame, &islands.widest).expect("a stack size");
    let mut output = Vec::new();
    run_main_native(
        Box::new(islands),
        limits,
        stack.min(STACK),
        &mut "".as_bytes(),
        &mut output,
        &mut NoTerminal,
    )
    .map_err(|e: RunError| e.to_string())
}

#[test]
fn a_run_frees_its_cached_cells_however_it_ends() {
    let _alone = alone();
    with_stack(STACK, || {
        let done = lowered(&source("IO.print \"done\""));
        let failed = lowered(&source("Fail.fail \"stop\""));
        let deep = lowered(&source("IO.print \"${count 100000}\""));
        let cases = [
            ("ended", &done.0, done.1, true),
            (
                "out of steps",
                &done.0,
                Limits {
                    steps: 150_000,
                    ..done.1
                },
                false,
            ),
            (
                "out of frames",
                &deep.0,
                Limits {
                    frames: 1_000,
                    ..deep.1
                },
                false,
            ),
            ("failed", &failed.0, failed.1, false),
        ];
        // Once first, for whatever is allocated on first use and kept.
        for &(_, program, limits, _) in &cases {
            let _ = run(program, limits);
        }
        for (what, program, limits, ok) in cases {
            let drained = cell_cache::drained();
            let before = LIVE.load(Ordering::Relaxed);
            let result = run(program, limits);
            assert_eq!(result.is_ok(), ok, "{what}: {result:?}");
            drop(result);
            let after = LIVE.load(Ordering::Relaxed);
            assert_eq!(after, before, "{what}: bytes left behind");
            if cell_cache::ENABLED {
                assert!(
                    cell_cache::drained() > drained,
                    "{what}: the run cached no cells"
                );
            }
        }
    });
}

// ------------------------------------------------ dropping through the cache

/// The number of kinds of value ([`kind`]).
const KINDS: usize = 13;

/// `v`'s kind. A new kind of value doesn't compile until it's here, and then
/// [`samples`] must have one.
fn kind(v: &Value) -> usize {
    match v {
        Value::Erased => 0,
        Value::Nat(_) => 1,
        Value::BigNat(_) => 2,
        Value::Int(_) => 3,
        Value::BigInt(_) => 4,
        Value::Text(_) => 5,
        Value::Float(_) => 6,
        Value::Tag(_) => 7,
        Value::Data(..) => 8,
        Value::Fun(_) => 9,
        Value::Delay(_) => 10,
        Value::Array(_) => 11,
        Value::Bytes(_) => 12,
    }
}

fn big() -> BigUint {
    BigUint::from(u64::MAX) * 1_000_003u32
}

fn closure(captures: Vec<Value>) -> Value {
    Value::Fun(Rc::new(Fun::Closure {
        lambda: 3,
        captures: captures.into(),
    }))
}

fn pap(args: Vec<Value>) -> Value {
    Value::Fun(Rc::new(Fun::Pap {
        head: closure(vec![Value::nat(big())]),
        args: args.into(),
    }))
}

/// New values of every kind, each sharing nothing.
fn samples() -> Vec<Value> {
    let text = || Value::text(Text::from("a text of its own"));
    let samples = vec![
        Value::Erased,
        Value::Nat(u64::MAX),
        Value::nat(big()),
        Value::Int(-1),
        Value::int(-BigInt::from(big())),
        text(),
        Value::float(1.5),
        Value::Tag(9),
        Value::data(1, [text()]),
        Value::data(1, [Value::Nat(1), text(), Value::data(2, [text()])]),
        // As many fields as the cache takes, and one more.
        Value::data_vec(1, (0..ARITIES).map(|_| text()).collect()),
        Value::data_vec(1, (0..=ARITIES).map(|_| text()).collect()),
        Value::Fun(Rc::new(Fun::Global(4))),
        // Captures and arguments held inline, and in a slice of their own.
        closure(vec![Value::data(1, [text()])]),
        closure((0..5).map(|_| Value::data(1, [text()])).collect()),
        pap(vec![Value::data(1, [text()])]),
        pap((0..5).map(|_| Value::data(1, [text()])).collect()),
        Value::Delay(Rc::new(Delay::Bind(Value::data(1, [text()]), text()))),
        Value::array(vec![]),
        Value::array(vec![text(), Value::data(1, [text()])]),
        Value::bytes(Bytes::whole(b"a buffer of its own".to_vec())),
    ];
    let kinds: BTreeSet<usize> = samples.iter().map(kind).collect();
    assert_eq!(kinds.len(), KINDS, "a kind of value has no sample");
    samples
}

/// The cached cells: each one's address and number of fields. They're
/// distinct, and their bytes and the cache's room make up its capacity.
fn cached(cache: &CellCache) -> Vec<(u64, u64)> {
    let mut cells = Vec::new();
    let mut seen = BTreeSet::new();
    for (head, n) in cache.heads.iter().zip(1..) {
        let mut cell = *head;
        while cell != 0 {
            assert!(seen.insert(cell), "a cell cached twice");
            cells.push((cell, n));
            // SAFETY: a cached block, whose first word is the next's address.
            #[allow(unsafe_code)]
            let next = unsafe { (cell as *const u64).read() };
            cell = next;
        }
    }
    let bytes: u64 = cells.iter().map(|c| block_bytes(c.1)).sum();
    assert_eq!(cache.room + bytes, CAP, "the room is wrong");
    cells
}

/// Runs `body` and checks it frees every byte it allocates, once.
fn leaves_nothing(what: &str, body: impl FnOnce()) {
    let before = LIVE.load(Ordering::Relaxed);
    body();
    let after = LIVE.load(Ordering::Relaxed);
    assert_eq!(after - before, 0, "{what}: bytes left behind");
}

#[test]
fn release_frees_each_kind_of_value_once() {
    let _alone = alone();
    // For whatever is allocated on first use and kept.
    drop(format!("{:?}", samples()));
    for i in 0..samples().len() {
        let sample = || samples().swap_remove(i);
        let what = format!("{:?}", sample());
        leaves_nothing(&format!("{what} alone"), || {
            CellCache::default().release(sample());
        });
        leaves_nothing(&format!("{what} in a cell"), || {
            let mut cache = CellCache::default();
            cache.release(Value::data(0, [Value::Nat(1), sample(), Value::Nat(2)]));
            assert!(cached(&cache).iter().any(|c| c.1 == 3), "{what}");
        });
        leaves_nothing(&format!("{what} in a cell, shared"), || {
            let mut cache = CellCache::default();
            let kept = sample();
            // Twice in one cell too, so two of three references go.
            cache.release(Value::data(0, [kept.clone(), Value::Nat(1), kept.clone()]));
            assert_eq!(cached(&cache).len(), 1, "{what}: only the outer cell");
            assert_eq!(format!("{kept:?}"), what);
            // The last reference is `kept`: a count left too high leaks.
            cache.release(kept);
        });
    }
}

/// Everything unique goes to the cache, a cell before its fields and the
/// last field first, as a plain drop frees them; so the first field's cell
/// is the next one taken.
#[test]
fn release_caches_every_cell_in_the_order_of_a_drop() {
    let _alone = alone();
    let address = |v: &Value| match v {
        Value::Data(_, cell) => cell.as_ptr() as u64 - 16,
        _ => unreachable!("a cell"),
    };
    let (a, b) = (
        Value::data(1, [Value::Nat(1)]),
        Value::data(1, [Value::Nat(2)]),
    );
    let want = vec![(address(&a), 1), (address(&b), 1)];
    let mut cache = CellCache::default();
    cache.release(Value::data(0, [a, b]));
    let cells = cached(&cache);
    assert_eq!(cells[..2], want);
    assert_eq!(cells.len(), 3);
}

/// With `RELEASE_CAP` bytes in the cache, cells are freed at once and it is
/// left as it was, though native code may still add to it.
#[test]
fn release_with_no_room_frees() {
    let _alone = alone();
    leaves_nothing("no room", || {
        let mut cache = CellCache::default();
        let left = CAP - RELEASE_CAP;
        cache.room = left + block_bytes(2) - 1;
        let before = LIVE.load(Ordering::Relaxed);
        cache.release(Value::data(
            0,
            [Value::data(1, [Value::Nat(1)]), Value::Nat(2)],
        ));
        // The inner cell of one field fits, the outer of two doesn't.
        assert_eq!(cache.heads[1], 0);
        assert_ne!(cache.heads[0], 0);
        assert_eq!(cache.room, left + block_bytes(2) - 1 - block_bytes(1));
        let live = LIVE.load(Ordering::Relaxed) - before;
        assert_eq!(live, block_bytes(1) as isize);
    });
}

/// The runtime makes no weak references; a cell that has one is still
/// given up properly, and never cached while the reference can see it.
#[test]
fn release_respects_a_weak_reference() {
    let _alone = alone();
    leaves_nothing("weak references", || {
        let mut cache = CellCache::default();
        let inner = Value::data(1, [Value::nat(big())]);
        let Value::Data(_, Fields(cell)) = &inner else {
            unreachable!("a cell")
        };
        let weak = Rc::downgrade(cell);
        cache.release(Value::data(0, [inner.clone(), Value::Nat(1)]));
        assert_eq!(weak.strong_count(), 1);
        cache.release(Value::data(0, [inner, Value::Nat(1)]));
        assert!(weak.upgrade().is_none());
        assert!(cached(&cache).iter().all(|c| c.1 == 2));
    });
}

/// Deep values are freed on a small stack: a million cells through each
/// kind of value that can hold another.
#[test]
fn release_does_not_recurse() {
    const DEPTH: u64 = 1_000_000;
    let _alone = alone();
    type Wrap = fn(u64, Value) -> Value;
    let list: Wrap = |i, rest| Value::data(1, [Value::Nat(i), rest]);
    let leaf = || Value::data(1, [Value::Nat(0), Value::Tag(0)]);
    let cases: [(&str, Wrap); 7] = [
        ("a list", list),
        ("a tree", |i, rest| {
            let leaf = Value::data(1, [Value::Nat(0), Value::Tag(0)]);
            if i % 2 == 0 {
                Value::data(2, [leaf, Value::Nat(i), rest])
            } else {
                Value::data(2, [rest, Value::Nat(i), leaf])
            }
        }),
        ("tuples in lists", |i, rest| {
            Value::data(1, [Value::data(0, [Value::Nat(i), rest]), Value::Tag(0)])
        }),
        ("closures", |i, rest| {
            Value::data(1, [Value::Nat(i), closure(vec![rest])])
        }),
        ("partial applications", |i, rest| {
            Value::data(1, [Value::Nat(i), pap(vec![rest])])
        }),
        ("arrays", |i, rest| {
            Value::data(1, [Value::Nat(i), Value::array(vec![rest])])
        }),
        ("delays", |i, rest| {
            Value::data(1, [Value::Nat(i), Value::Delay(Rc::new(Delay::Now(rest)))])
        }),
    ];
    // Small beside a million of anything; the thread itself is started
    // once first, for what that keeps.
    let run = |name: &'static str, wrap: Wrap, depth: u64| {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(move || {
                leaves_nothing(name, || {
                    let deep = (0..depth).fold(leaf(), |rest, i| wrap(i, rest));
                    CellCache::default().release(deep);
                });
            })
            .expect("a thread")
            .join()
            .unwrap_or_else(|_| panic!("{name}"));
    };
    for (name, wrap) in cases {
        run(name, wrap, DEPTH);
    }
    // Each cell holds the next twice: shared, so walked once each.
    run(
        "doubled links",
        |_, rest| Value::data(1, [rest.clone(), rest]),
        DEPTH,
    );
}

/// A constructor cell with more fields than its match takes, as a mistake
/// in the runtime could build: the match takes its own fields, the others
/// are dropped, and no cell goes on the list for another size, whether the
/// match frees the cell or keeps it to rebuild in.
#[test]
fn a_cell_of_another_size_is_taken_apart_safely() {
    use stitchwort_rt::Executor;
    use stitchwort_rt::code::Instr;
    use stitchwort_rt::native_abi::NativeExecutor;
    let _alone = alone();
    // Recursive, so that neither is inlined.
    let source = "import Std (IO, List, Nat)

type Two = | MkTwo (first: List Nat) (second: List Nat)

def drain: Nat → Two → List Nat
  | Zero, MkTwo first _ => first
  | Succ n, MkTwo first second => drain n (MkTwo second first)

def swap: Nat → Two → Two
  | Zero, two => two
  | Succ n, MkTwo first second => swap n (MkTwo second first)

def main(): {IO} () :=
  let two := swap 3 (MkTwo [1] [2])
  IO.print \"${(drain 2 two).length}\"
";
    with_stack(STACK, || {
        let (program, limits) = lowered(source);
        let round = || {
            let image = stitchwort_rt::code::compile(&program);
            let unpacks = image
                .codes
                .iter()
                .flat_map(|c| c.instrs.iter())
                .filter(|i| matches!(i, Instr::Unpack { .. }))
                .count();
            assert!(unpacks >= 2, "nothing here takes a cell apart: {unpacks}");
            let function = |name: &str| {
                let found = program.globals.iter().position(|g| g.name.contains(name));
                u32::try_from(found.unwrap_or_else(|| panic!("no {name}"))).expect("fits")
            };
            let (drain, swap) = (function("drain"), function("swap"));
            let islands = compile(&program, image, Options::default()).expect("compiles");
            let stack = stack_for(limits.frames as u64, islands.max_frame, &islands.widest)
                .expect("a stack size");
            let mut executor = NativeExecutor::new(Box::new(islands), limits, stack.min(STACK));
            let list = |n: u64| Value::data(1, [Value::Nat(n), Value::Tag(0)]);
            let mut call = |f: u32, args: Vec<Value>| {
                let f = executor.global(f).expect("a function").expect("a value");
                format!("{:?}", executor.call(f, args).expect("runs"))
            };
            let two = |extra: u64| {
                let more = (0..extra).map(|_| Value::text(Text::from("one too many")));
                Value::data_vec(0, [list(1), list(2)].into_iter().chain(more).collect())
            };
            // `drain 0` frees the cell; the others keep it to rebuild in.
            let cases = [(drain, 0), (drain, 3), (swap, 3)];
            let wants = cases.map(|(f, n)| call(f, vec![Value::Nat(n), two(0)]));
            for extra in [0, 1, 9] {
                let whole = two(extra);
                for ((f, n), want) in cases.iter().zip(&wants) {
                    let mut call = |two| call(*f, vec![Value::Nat(*n), two]);
                    // Unique, then shared with `whole`; twice, to draw on
                    // whatever the first left on the free list.
                    for _ in 0..2 {
                        assert_eq!(&call(two(extra)), want, "{extra} extra");
                        assert_eq!(&call(whole.clone()), want, "{extra} extra, shared");
                    }
                }
                assert_eq!(format!("{whole:?}"), format!("{:?}", two(extra)));
            }
        };
        // Once first, for whatever is allocated on first use and kept.
        round();
        leaves_nothing("cells of another size", round);
    });
}

const TOKENS: &str = "import Std (IO, List, Nat)

type Two = | MkTwo (first: List Nat) (second: List Nat)

def swap: Nat → Two → Two
  | Zero, two => two
  | Succ n, MkTwo first second => swap n (MkTwo second first)

def renew (fuel: Nat) (two: Two): Two :=
  match two with
    | MkTwo _ second => match fuel with
      | Zero => two
      | Succ n => renew n (MkTwo second [n])

def deep: Nat → Nat
  | Zero => 1
  | Succ n => 2 * deep n

def between: Nat → Two → Two
  | Zero, two => two
  | Succ n, MkTwo first second => between n (MkTwo [deep n, ..second] first)

def bothKept: Nat → Two → List Two
  | Zero, two => [two, two]
  | Succ n, two => match two with
    | MkTwo first second => [two, ..bothKept n (MkTwo second first)]

def main(): {IO} () :=
  let two := swap 3 (between 4 (renew 2 (MkTwo [1] [2])))
  match swap 1 two with
    | MkTwo first _ => IO.print \"${first.length} ${(bothKept 2 two).length}\"
";

/// A constructor takes a token's cell with no test but whether there is one
/// (`tokens`), so no token may be a cell of another size, or one something
/// else refers to: a cell kept from a value dropped whole (`renew`), which
/// a mistake in the runtime could have given more fields, and cells shared
/// before and while they are rebuilt.
#[test]
fn a_token_is_a_cell_of_its_size_nothing_else_has() {
    use stitchwort_rt::Executor;
    use stitchwort_rt::code::Instr;
    use stitchwort_rt::native_abi::NativeExecutor;
    let _alone = alone();
    with_stack(STACK, || {
        let (program, limits) = lowered(TOKENS);
        let round = || {
            let image = stitchwort_rt::code::compile(&program);
            let has = |wanted: fn(&Instr) -> bool| {
                (image.codes.iter()).any(|c| c.instrs.iter().any(wanted))
            };
            assert!(has(|i| matches!(i, Instr::DropReuse { size: 2, .. })));
            assert!(has(|i| matches!(i, Instr::CtorReuse { .. })));
            let function = |name: &str| {
                let found = program.globals.iter().position(|g| g.name.contains(name));
                u32::try_from(found.unwrap_or_else(|| panic!("no {name}"))).expect("fits")
            };
            let functions = ["swap", "renew", "between", "bothKept"].map(function);
            let islands = compile(&program, image, Options::default()).expect("compiles");
            let stack = stack_for(limits.frames as u64, islands.max_frame, &islands.widest)
                .expect("a stack size");
            let mut executor = NativeExecutor::new(Box::new(islands), limits, stack.min(STACK));
            let list = |n: u64| Value::data(1, [Value::Nat(n), Value::Tag(0)]);
            let mut call = |f: u32, n: u64, two: Value| {
                let f = executor.global(f).expect("a function").expect("a value");
                let ran = executor.call(f, vec![Value::Nat(n), two]).expect("runs");
                format!("{ran:?}")
            };
            let two = |extra: u64| {
                let more = (0..extra).map(|_| Value::text(Text::from("one too many")));
                Value::data_vec(0, [list(1), list(2)].into_iter().chain(more).collect())
            };
            // One step and more, so that each cell built is seen in a result.
            for (f, n) in functions.iter().flat_map(|f| [(*f, 1), (*f, 3)]) {
                let want = call(f, n, two(0));
                for extra in [0, 1, 9] {
                    // `bothKept` shows the cell it was given, extra fields
                    // and all.
                    if f == functions[3] && extra > 0 {
                        continue;
                    }
                    let whole = two(extra);
                    for _ in 0..2 {
                        assert_eq!(call(f, n, two(extra)), want, "{extra} extra");
                        assert_eq!(call(f, n, whole.clone()), want, "{extra} extra, shared");
                    }
                    assert_eq!(format!("{whole:?}"), format!("{:?}", two(extra)));
                }
            }
        };
        round();
        leaves_nothing("tokens", round);
    });
}

/// A run stopped by any step or frame limit frees everything it allocated:
/// `between` calls `deep` after taking its cell apart and before it builds
/// in it, so some stop there.
#[test]
fn a_run_stopped_holding_a_token_frees_everything() {
    let _alone = alone();
    with_stack(STACK, || {
        let (program, limits) = lowered(TOKENS);
        run(&program, limits).expect("runs");
        type At = fn(u64, Limits) -> Limits;
        let steps: At = |n, limits| Limits { steps: n, ..limits };
        let frames: At = |n, limits| Limits {
            frames: n as usize,
            ..limits
        };
        for at in [steps, frames] {
            let mut stopped = 0;
            while run(&program, at(stopped, limits)).is_err() {
                leaves_nothing(&format!("stopped at limit {stopped}"), || {
                    run(&program, at(stopped, limits)).expect_err("stops");
                });
                stopped += 1;
            }
            assert!(stopped > 3, "{stopped}");
        }
    });
}

/// A `match` on two constructors takes the arm of the value's tag, and a
/// tag of neither, as a mistake in the runtime could build, stops the
/// process rather than taking an arm. That run is this test again, in a
/// process of its own.
#[test]
fn a_tag_of_no_constructor_stops_the_process() {
    use std::os::unix::process::ExitStatusExt;
    use stitchwort_rt::Executor;
    use stitchwort_rt::code::Instr;
    use stitchwort_rt::native_abi::NativeExecutor;
    const TAG: &str = "STITCHWORT_TEST_TAG_OF_NO_CONSTRUCTOR";
    let _alone = alone();
    let source = "import Std (IO, Nat)

type Side = | Left | Right

def pick: Nat → Side → Nat
  | Zero, Left => 10
  | Zero, Right => 20
  | Succ n, side => pick n side

def main(): {IO} () :=
  IO.print \"${pick 2 Left} ${pick 3 Right}\"
";
    let pick = |tag: u32| {
        let (program, limits) = lowered(source);
        let image = stitchwort_rt::code::compile(&program);
        let f = (program.globals.iter())
            .position(|g| g.name.contains("pick"))
            .expect("`pick`");
        let code = &image.codes[image.global_code[f].expect("code") as usize];
        assert!(
            code.instrs
                .iter()
                .any(|i| matches!(i, Instr::Switch { table, .. }
                if code.tables[*table as usize].len() == 2)),
            "no two-way switch"
        );
        let islands = compile(&program, image, Options::default()).expect("compiles");
        let stack = stack_for(limits.frames as u64, islands.max_frame, &islands.widest)
            .expect("a stack size");
        let mut executor = NativeExecutor::new(Box::new(islands), limits, stack.min(STACK));
        let f = executor
            .global(f as u32)
            .expect("a function")
            .expect("a value");
        let ran = executor.call(f, vec![Value::Nat(1), Value::Tag(tag)]);
        format!("{:?}", ran.expect("runs"))
    };
    if let Ok(tag) = std::env::var(TAG) {
        let tag = tag.parse().expect("a tag");
        println!("took an arm: {}", with_stack(STACK, move || pick(tag)));
        return;
    }
    with_stack(STACK, move || {
        assert_eq!([pick(0), pick(1)], ["Nat(10)", "Nat(20)"]);
    });
    for tag in ["2", "7", "4294967295"] {
        let ran = std::process::Command::new(std::env::current_exe().expect("this test"))
            .args([
                "--exact",
                "a_tag_of_no_constructor_stops_the_process",
                "--nocapture",
            ])
            .env(TAG, tag)
            .output()
            .expect("runs");
        let said = String::from_utf8_lossy(&ran.stdout);
        assert!(!said.contains("took an arm"), "tag {tag}: {said}");
        assert!(ran.status.signal().is_some(), "tag {tag}: {:?}", ran.status);
    }
}
