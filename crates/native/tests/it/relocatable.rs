//! Stage S4 of docs/proposals/standalone-executables.md: the code generator
//! bakes no host address into the code, so the same code can go into an
//! object file and run in another process. The check: the Cranelift IR of
//! every function is the same text when the same program is lowered twice,
//! at other addresses (any address of the image, the program, an operation
//! or a cache would differ). `n1::listing` also runs the audit of every
//! integer constant against the host's objects, which every native test
//! runs in debug builds.

use crate::common::*;
use stitchwort_driver::driver::with_stack;
use stitchwort_native::n1::{Options, listing};
use stitchwort_rt::Program;
use stitchwort_rt::code::{self, Image};

/// Everything that reaches the host's memory: constants in cells (a big
/// number, texts), operations off the fast paths, a `NumSwitch` with a big
/// entry, `Apply` sites (each with a cache), closures, and `Unpack` (which
/// traced counting does through the runtime).
const REACHES: &str = r#"import Std (IO, List, Text, Int)

def grow: Nat → Nat → Nat
  | Zero, acc => acc
  | Succ n, acc => grow n (acc * 3 + n)

def shrink: Nat → Nat
  | 0 => 100
  | 18446744073709551616 => 102
  | Succ n => n

def huge (n: Nat): Nat := n + 36893488147419103232

def sign: Int → Text
  | OfNat Zero => "zero"
  | OfNat (Succ n) => "+${n + 1}"
  | NegSucc n => "-${n + 1}"

def bump: List Nat → List Nat
  | [] => []
  | Cons x rest => Cons (x + 1) (bump rest)

def add (a: Nat) (b: Nat): Nat := a + b

def run (k: Nat): Text :=
  let xs := bump (List.map (List.range 0 k) (x => x * k + 1))
  let total := List.foldLeft xs (huge (grow k 1)) add
  "${shrink total} ${shrink 18446744073709551616} " ++ sign (Int.OfNat k - Int.OfNat 100)

def main(): {IO} () :=
  IO.print (run 50)
"#;

/// The listing of `program`'s islands.
fn listed(program: &Program, image: &Image, trace_refcounts: bool) -> String {
    let options = Options {
        trace_refcounts,
        count_bodies: false,
        pc_map: false,
        number_words: false,
    };
    listing(program, image, options).unwrap_or_else(|e| panic!("{e:#?}"))
}

#[test]
fn the_code_is_the_same_wherever_the_program_is() {
    with_stack(STACK, || {
        // Both kept alive, so the second is elsewhere in memory.
        let (one, _) = lowered(REACHES);
        let (other, _) = lowered(REACHES);
        let (one_image, other_image) = (code::compile(&one), code::compile(&other));
        assert_ne!(
            one_image.pool.as_ptr(),
            other_image.pool.as_ptr(),
            "the two images are at one address"
        );
        // Counting inline and through the runtime (which has its own
        // `Unpack`), as `run --native` and the trace tests compile.
        for trace in [false, true] {
            let first = listed(&one, &one_image, trace);
            let second = listed(&other, &other_image, trace);
            if first != second {
                let line = first
                    .lines()
                    .zip(second.lines())
                    .find(|(a, b)| a != b)
                    .map(|(a, b)| format!("{a}\n{b}"));
                panic!("the code differs between lowerings: {line:?}");
            }
        }
    });
}

/// `STITCHWORT_NATIVE_PC_MAP=FILE` writes, as the code is loaded, each
/// body's address in this process and size, its instructions and its
/// stretches (`crates/native/src/pc_map_file.rs`): the map a profiler's
/// sampled addresses are looked up in. The bodies lie apart, their
/// stretches cover them, and the program runs as before.
#[test]
fn the_pc_map_file_places_each_body_where_it_was_loaded() {
    let path = std::env::temp_dir().join(format!("sw-pc-map-{}.txt", std::process::id()));
    let _ = std::fs::remove_file(&path);
    // SAFETY: nextest runs each test in a process of its own, so no other
    // thread reads the environment while it is set.
    #[allow(unsafe_code)]
    unsafe {
        std::env::set_var("STITCHWORT_NATIVE_PC_MAP", &path);
    }
    let ran = with_stack(STACK, || {
        let (program, limits) = lowered(REACHES);
        native(&program, limits, false).0
    });
    assert!(ran.1.is_ok(), "{ran:?}");
    let text = std::fs::read_to_string(&path).expect("a map file");
    let _ = std::fs::remove_file(&path);
    // (start, size, symbol, end of the last stretch)
    let mut bodies: Vec<(u64, u64, String, u64)> = Vec::new();
    for line in text.lines() {
        let (kind, rest) = line.split_once(' ').expect("a field");
        match kind {
            "B" => {
                let mut f = rest.splitn(3, ' ');
                let start = f.next().expect("start").trim_start_matches("0x");
                let start = u64::from_str_radix(start, 16).expect("hex start");
                let size = f.next().expect("size").parse().expect("size");
                bodies.push((start, size, f.next().expect("symbol").to_string(), 0));
            }
            "S" => {
                let f: Vec<&str> = rest.split(' ').collect();
                let last = bodies.last_mut().expect("a body first");
                assert_eq!(f[0].parse::<u64>().expect("from"), last.3, "{line}");
                last.3 = f[1].parse().expect("to");
            }
            "I" => {}
            other => panic!("unknown record {other}"),
        }
    }
    assert!(
        bodies.iter().any(|b| b.2.starts_with("Main.run#")),
        "{bodies:?}"
    );
    for (_, size, symbol, covered) in &bodies {
        assert_eq!(size, covered, "{symbol}");
    }
    bodies.sort();
    for pair in bodies.windows(2) {
        assert!(pair[0].0 + pair[0].1 <= pair[1].0, "{pair:?}");
    }
}

/// The compiled `Text.fold` takes a count of its function for each call.
/// The allocation trace (`trace_refcounts`) only sees counts made by the
/// runtime, so under it that count must be a call to `sw_inc`, as every
/// other clone is (SW-1946, N9).
#[test]
fn traced_text_fold_counts_its_function_through_the_runtime() {
    const FOLD: &str = r#"import Std (IO, Text)

def main(): {IO} () :=
  IO.print (Text.fold "abc" "" (c acc => acc ++ "x"))
"#;
    with_stack(STACK, || {
        let (program, _) = lowered(FOLD);
        let image = code::compile(&program);
        let untraced = listed(&program, &image, false);
        let traced = listed(&program, &image, true);
        // The fold's own function (`u4:0`): each of its two call sites
        // takes the count.
        let calls = |text: &str| {
            let fold = text.split("function u4:0").nth(1).expect("a Text.fold");
            let fold = fold.split("function u").next().expect("its end");
            fold.matches("call fn").count()
        };
        assert_eq!(calls(&traced), calls(&untraced) + 2, "{traced}");
    });
}
