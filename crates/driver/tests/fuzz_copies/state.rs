//! Copies of an array that a `State` holds: a change of it by `State.modify`
//! copies it where something read before still holds it, and the check must
//! warn of that (`W-ARRAY-COPY`; SW-9239).
//!
//! No such definition has a time, so the inequality of [`super`] says nothing
//! of them. The property here is about the warnings: a run of a program
//! without loops makes no more copies than there are changes warned of, and one
//! with loops, whose changes may each copy more than once, none unless one is
//! warned of. A warning of a copy that no run makes is loose, and only counted.
//!
//! A program is a list of statements: values read from the state, functions
//! that have captured them, functions of those, records of functions, calls,
//! and changes of the state that use any of them. A function that performs
//! operations and is given one of these isn't made: what it does to the state
//! isn't seen, as docs/codes/W-ARRAY-COPY.md says.

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use stitchwort_core::collections::HashSet;
use stitchwort_driver::driver::{Session, with_stack};

use super::generate::Rng;
use super::{SIZE, STACK, asked, out_dir, session};

const PRELUDE: &str = "namespace States

import Std (Array, IO, List, Nat, State)

type Game = { cells: Array Nat, more: Array Nat, turn: Nat }
type Tools = { plus: Nat → Nat, tag: Nat }

def addTurn (game: Game) (i: Nat): Nat := i + game.turn
def readCell (game: Game) (i: Nat): Nat := i + game.cells.getOr i 0
def applyTo (f: Nat → Nat) (n: Nat): Nat := match n with
  | Zero => f 0
  | Succ k => applyTo f k
def start (n: Nat): Game := { cells = Array.replicate n 0, more = Array.replicate n 1, turn = 3 }
";

const CASES: usize = 96;

/// A program: its statements, each a line or a block of them, and the number
/// it answers with.
#[derive(Clone, Debug)]
struct Steps {
    lines: Vec<String>,
    answer: String,
}

impl Steps {
    fn source(&self, name: &str) -> String {
        let mut out = format!("def {name} (): {{State Game}} Nat :=\n");
        for line in &self.lines {
            out.push_str("  ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str(&format!("  {}\n", self.answer));
        out
    }

    /// The program as the definition `name`, and `main` that runs it.
    fn with_main(&self, name: &str, main: &str) -> String {
        format!(
            "\n{}\ndef {main} (): {{IO}} () :=\n  let args := IO.args ()\n  \
             let (after, n) := State.run (start ({SIZE} + args.length)) (() => {name} ())\n  \
             IO.print \"${{after.cells.getOr 1 0 + after.more.getOr 1 0 + n}}\"\n",
            self.source(name)
        )
    }

    /// The program as a file of its own.
    fn whole(&self) -> String {
        format!("{PRELUDE}{}", self.with_main("changes", "main"))
    }

    fn loops(&self) -> bool {
        self.lines.iter().any(|line| line.contains(".forEach"))
    }
}

/// The names in scope, by what they are.
#[derive(Default)]
struct Names {
    games: Vec<String>,
    arrays: Vec<String>,
    functions: Vec<String>,
    tools: Vec<String>,
    numbers: Vec<String>,
    made: usize,
}

struct Maker {
    rng: Rng,
    names: Names,
    /// Whether it may loop, and whether it may read arrays or games whole.
    loops: bool,
    whole: bool,
}

impl Maker {
    fn fresh(&mut self, base: &str) -> String {
        self.names.made += 1;
        format!("{base}{}", self.names.made)
    }

    fn one_of(&mut self, names: &[String]) -> Option<String> {
        (!names.is_empty()).then(|| self.rng.pick(names).clone())
    }

    /// A number that reads something in scope, in brackets.
    fn number(&mut self) -> String {
        let (games, arrays) = (self.names.games.clone(), self.names.arrays.clone());
        let (functions, tools) = (self.names.functions.clone(), self.names.tools.clone());
        let numbers = self.names.numbers.clone();
        let found = match self.rng.below(12) {
            0 => None,
            1 | 2 => (self.one_of(&games)).map(|g| format!("{g}.turn")),
            3 => (self.one_of(&games)).map(|g| format!("({g}.cells.getOr 1 0)")),
            4 => (self.one_of(&games)).map(|g| format!("(addTurn {g} 1)")),
            5 => (self.one_of(&arrays)).map(|a| format!("({a}.getOr 1 0)")),
            6 | 7 => (self.one_of(&functions)).map(|f| format!("({f} 2)")),
            8 => (self.one_of(&functions)).map(|f| format!("(applyTo {f} 2)")),
            9 => (self.one_of(&functions)).map(|f| format!("([1, 2].map {f}).length")),
            10 => (self.one_of(&tools)).map(|t| format!("({t}.plus 2)")),
            _ => self.one_of(&numbers),
        };
        found.unwrap_or_else(|| self.rng.below(5).to_string())
    }

    fn function(&mut self) -> String {
        let games = self.names.games.clone();
        let functions = self.names.functions.clone();
        let found = match self.rng.below(5) {
            0 => (self.one_of(&games)).map(|g| format!("addTurn {g}")),
            1 => (self.one_of(&games)).map(|g| format!("readCell {g}")),
            2 => (self.one_of(&functions)).map(|f| format!("(i: Nat) => {f} ({f} i)")),
            _ => None,
        };
        found.unwrap_or_else(|| format!("(i: Nat) => i + {}", self.number()))
    }

    /// A change of the state by a function.
    fn change(&mut self) -> String {
        let n = self.number();
        let change = match self.rng.below(10) {
            0..=3 => format!("{{ g | cells = g.cells.set 1 {n} }}"),
            4 => format!("{{ g | cells = g.cells.push {n} }}"),
            5 => format!("{{ g | more = g.more.set 1 {n} }}"),
            6 => format!("{{ g | cells = g.cells.set 1 {n}, more = g.more.set 0 2 }}"),
            7 => format!("{{ g | turn = {n} }}"),
            8 => format!("if g.turn == 3 then {{ g | cells = g.cells.set 0 {n} }} else g"),
            _ => format!("{{ g | cells = Array.replicate 5 {n} }}"),
        };
        format!("State.modify (g => {change})")
    }

    fn statement(&mut self) -> String {
        let games = self.names.games.clone();
        match self.rng.below(20) {
            0..=1 => {
                let name = self.fresh("old");
                self.names.games.push(name.clone());
                format!("let {name} := State.get ()")
            }
            2..=5 => {
                let function = self.function();
                let name = self.fresh("f");
                self.names.functions.push(name.clone());
                format!("let {name}: Nat → Nat := {function}")
            }
            6 => {
                let function = self.function();
                let name = self.fresh("tools");
                self.names.tools.push(name.clone());
                format!("let {name}: Tools := {{ plus = {function}, tag = 1 }}")
            }
            7..=8 => {
                let number = self.number();
                let name = self.fresh("n");
                self.names.numbers.push(name.clone());
                format!("let {name}: Nat := {number}")
            }
            9 if self.whole => match self.one_of(&games) {
                Some(g) if self.rng.chance(50) => {
                    let name = self.fresh("cells");
                    self.names.arrays.push(name.clone());
                    format!("let {name} := {g}.cells")
                }
                Some(g) => {
                    let name = self.fresh("same");
                    self.names.games.push(name.clone());
                    format!("let {name} := {g}")
                }
                None => self.change(),
            },
            10 if self.whole => match self.one_of(&games) {
                Some(g) if self.rng.chance(50) => format!("State.put {g}"),
                Some(g) => format!("State.put {{ {g} | turn = {} }}", self.number()),
                None => self.change(),
            },
            11 => format!("if {} > 2 then {}", self.number(), self.change()),
            12 if self.loops => format!("[0, 1].forEach (i => {})", self.change()),
            _ => self.change(),
        }
    }
}

fn steps(seed: u64, case: usize) -> Steps {
    let mut rng = Rng::for_case(seed ^ 0x9239, case as u64);
    let loops = rng.chance(20);
    let whole = rng.chance(40);
    let count = 2 + rng.below(6);
    let mut maker = Maker {
        rng,
        names: Names::default(),
        loops,
        whole,
    };
    maker.names.games.push("old".into());
    let mut lines = vec!["let old := State.get ()".to_string()];
    lines.extend((0..count).map(|_| maker.statement()));
    lines.push(maker.change());
    let answer = maker.number();
    Steps { lines, answer }
}

#[derive(Clone, Copy, Debug)]
struct Seen {
    copies: u64,
    warned: usize,
    loops: bool,
}

impl Seen {
    fn unwarned(&self) -> bool {
        self.copies > self.warned as u64 && !(self.loops && self.warned > 0)
    }
}

/// The copies that each program makes and the changes of it warned of, or why
/// it doesn't check or run.
fn measure(programs: &[Steps]) -> Vec<Result<Seen, String>> {
    let mut source = PRELUDE.to_string();
    let mut starts = Vec::new();
    for (i, p) in programs.iter().enumerate() {
        starts.push(source.len());
        source.push_str(&p.with_main(&format!("s{i}"), &format!("runS{i}")));
    }
    starts.push(source.len());
    let mut session: Session = session();
    if let Err(errors) = session.load("states.sw", &source) {
        if let [_] = programs {
            let why = errors
                .iter()
                .find(|e| e.code.starts_with("E-"))
                .map(|e| format!("{} {}", e.code, e.message));
            return vec![Err(why.unwrap_or_else(|| "no error".into()))];
        }
        return (programs.iter())
            .flat_map(|p| measure(std::slice::from_ref(p)))
            .collect();
    }
    let sites: HashSet<(u32, u32)> = (session.warnings.iter())
        .filter(|w| w.code == "W-ARRAY-COPY")
        .filter_map(|w| w.labels.first())
        .map(|l| (l.span.start, l.span.end))
        .collect();
    (programs.iter().enumerate())
        .map(|(i, p)| {
            let warned = (sites.iter())
                .filter(|(at, _)| (starts[i]..starts[i + 1]).contains(&(*at as usize)))
                .count();
            let main = session
                .main_named(&format!("States.runS{i}"), "states")
                .map_err(|d| d.message.clone())?;
            stitchwort_rt::reset_array_copies();
            session
                .run_main_fast(&main, &mut &b""[..], &mut Vec::new())
                .map_err(|e| e.to_string())?;
            Ok(Seen {
                copies: stitchwort_rt::array_copies().count,
                warned,
                loops: p.loops(),
            })
        })
        .collect()
}

/// `p` with every statement left out that it shows the find without.
fn shrink(p: &Steps) -> Steps {
    let shows =
        |p: &Steps| matches!(&measure(std::slice::from_ref(p))[..], [Ok(seen)] if seen.unwarned());
    let mut p = p.clone();
    let without_answer = Steps {
        answer: "0".into(),
        ..p.clone()
    };
    if shows(&without_answer) {
        p = without_answer;
    }
    let mut i = 0;
    while i < p.lines.len() {
        let mut less = p.clone();
        less.lines.remove(i);
        if shows(&less) {
            p = less;
            i = 0;
        } else {
            i += 1;
        }
    }
    p
}

/// A `State.modify` that copies the array the state holds is warned of.
#[test]
fn no_copy_of_a_state_goes_unwarned() {
    let (seed, cases) = asked("FUZZ_STATES", CASES, |seed, case| steps(seed, case).whole());
    let dump = std::env::var("FUZZ_DUMP").is_ok_and(|v| v == "1");
    let counts: [AtomicUsize; 4] = Default::default();
    let [copying, exact, loose, unchecked] = &counts;
    let finds: Mutex<Vec<(usize, Seen)>> = Mutex::default();
    super::in_batches(&cases, &|some| {
        let programs: Vec<Steps> = some.iter().map(|&c| steps(seed, c)).collect();
        if dump {
            for (case, p) in some.iter().zip(&programs) {
                let path = out_dir().join(format!("state-{seed:#x}-{case}.sw"));
                std::fs::write(path, p.whole()).expect("write a program");
            }
        }
        for (&case, seen) in some.iter().zip(measure(&programs)) {
            let seen = match seen {
                Ok(seen) => seen,
                Err(why) => {
                    eprintln!("case {case} doesn't check or run: {why}");
                    unchecked.fetch_add(1, Ordering::Relaxed);
                    continue;
                }
            };
            copying.fetch_add(usize::from(seen.copies > 0), Ordering::Relaxed);
            exact.fetch_add(
                usize::from(seen.copies == seen.warned as u64),
                Ordering::Relaxed,
            );
            loose.fetch_add(
                usize::from(seen.copies < seen.warned as u64),
                Ordering::Relaxed,
            );
            if seen.unwarned() {
                finds.lock().unwrap().push((case, seen));
            }
        }
    });
    let [copying, exact, loose, unchecked] = counts.map(AtomicUsize::into_inner);
    let mut finds = finds.into_inner().unwrap();
    finds.sort_by_key(|(case, _)| *case);
    eprintln!(
        "{} programs that change a state, from seed {seed:#x}: {copying} copy an array, {exact} \
         are warned of as many copies as they make, {loose} of more, {} of fewer, {unchecked} \
         don't check or run",
        cases.len(),
        finds.len(),
    );
    let texts: Vec<String> = with_stack(STACK, || {
        (finds.iter().take(6))
            .map(|(case, seen)| {
                let p = shrink(&steps(seed, *case));
                let path = out_dir().join(format!("unwarned-{seed:#x}-{case}.sw"));
                std::fs::write(path, p.whole()).expect("write a find");
                format!("case {case}, {seen:?}, shrunk to\n{}", p.source("changes"))
            })
            .collect()
    });
    assert!(finds.is_empty(), "{}", texts.join("\n"));
    assert_eq!(unchecked, 0, "programs that don't check or run");
}

const SET: &str = "State.modify (g => { g | cells = g.cells.set 1 2 })";
const SET_OLD_TURN: &str = "State.modify (g => { g | cells = g.cells.set 1 old.turn })";

/// The first change that copies is the one warned of: what it leaves in the
/// state is new, so the next change of the same array is in place, unless the
/// old state was put back or the first may not have run (SW-9240).
#[test]
fn of_changes_in_a_row_the_first_is_warned_of() {
    let set_more = "State.modify (g => { g | more = g.more.set 1 2 })";
    let maybe = "if old.turn == 1 then State.modify (g => { g | cells = g.cells.set 1 2 })";
    let rows: [(&[&str], u64, usize); 5] = [
        (&[SET, SET, SET_OLD_TURN], 1, 1),
        (&[SET, set_more, SET, SET_OLD_TURN], 2, 2),
        (
            &["State.modify (g => { g | turn = 1 })", SET_OLD_TURN],
            1,
            1,
        ),
        (&[SET, "State.put old", SET_OLD_TURN], 2, 2),
        (&[maybe, SET_OLD_TURN], 1, 2),
    ];
    check_rows(&rows);
}

/// Runs each row's statements after `let old := State.get ()`, and compares the
/// copies made and the changes warned of with the row's.
fn check_rows(rows: &[(&[&str], u64, usize)]) {
    let programs: Vec<Steps> = (rows.iter())
        .map(|(lines, ..)| Steps {
            lines: (["let old := State.get ()"].iter().chain(*lines))
                .map(|line| line.to_string())
                .collect(),
            answer: "0".into(),
        })
        .collect();
    let seen = with_stack(STACK, || measure(&programs));
    for ((lines, copies, warned), seen) in rows.iter().zip(seen) {
        let seen = seen.expect("a program that checks and runs");
        assert_eq!((seen.copies, seen.warned), (*copies, *warned), "{lines:#?}");
    }
}
