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
//! changes of the state that use any of them, functions that make such a change,
//! and a `match` or an `if` with statements in its arms.

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use stitchwort_core::collections::HashSet;
use stitchwort_driver::driver::{Session, with_stack};

use super::generate::Rng;
use super::{SIZE, STACK, asked, out_dir, session};

const PRELUDE: &str = "namespace States

import Std (Array, IO, List, Nat, Option, State)

type Game = { cells: Array Nat, more: Array Nat, turn: Nat }
type Tools = { plus: Nat → Nat, tag: Nat }

def addTurn (game: Game) (i: Nat): Nat := i + game.turn
def readCell (game: Game) (i: Nat): Nat := i + game.cells.getOr i 0
def applyTo (f: Nat → Nat) (n: Nat): Nat := match n with
  | Zero => f 0
  | Succ k => applyTo f k
def some (n: Nat): Option Nat := if n > 2 then Some n else None
def setTo (n: Nat) (g: Game): Game := { g | cells = g.cells.set 1 n }
def setFrom (game: Game) (g: Game): Game := { g | cells = g.cells.set 1 game.turn }
def mark (n: Nat): {State Game} () := State.modify (g => { g | cells = g.cells.set 1 n })
def markFrom (game: Game) (n: Nat): {State Game} () :=
  State.modify (g => { g | cells = g.cells.set 1 (game.turn + n) })
def markBy (f: Nat → Nat) (n: Nat): {State Game} () := match n with
  | Zero => ()
  | Succ k => State.modify (g => { g | cells = g.cells.set 1 (f k) })
def Game.swap (game: Game): Game := { game | cells = game.more, more = game.cells }
def swap (): {State Game} () := State.modify Game.swap
def now (): {State Game} Game := State.get ()
def cellsNow (): {State Game} Array Nat := (now ()).cells
def markDeep (n: Nat): {State Game} () := mark n
def markDeeper (n: Nat): {State Game} () := match n with
  | Zero => markDeep 1
  | Succ k => markDeeper k
def swapDeep (): {State Game} () := swap ()
def swapAndMark (n: Nat): {State Game} () :=
  swapDeep ()
  markDeep n
def putBack (game: Game): {State Game} () := State.put game
def putBackDeep (game: Game): {State Game} () := putBack game
def putBackLate (n: Nat) (game: Game): {State Game} () := match n with
  | Zero => State.put game
  | Succ k => putBackLate k game
def markOften (n: Nat): {State Game} () := match n with
  | Zero => ()
  | Succ k =>
    mark k
    markOften k
def pick (k: Nat) (old: Game) (new: Game): Game := match k with
  | Zero =>
    let first := old.cells.getOr 1 0
    { new | cells = new.cells.set 1 (first + old.turn) }
  | Succ m => pick m old new
def pickLate (k: Nat) (old: Game) (new: Game): Game := match k with
  | Zero =>
    let next := { new | cells = new.cells.set 1 4 }
    { next | turn = old.cells.getOr 1 0 }
  | Succ m => pickLate m old new
def pickArray (k: Nat) (old: Array Nat) (new: Array Nat): Array Nat := match k with
  | Zero => new.set 1 (old.getOr 1 0)
  | Succ m => pickArray m old new
def pickSame (k: Nat) (game: Game): Game := pick k game game
def start (n: Nat): Game := { cells = Array.replicate n 0, more = Array.replicate n 1, turn = 3 }
";

const CASES: usize = 96;

/// A program: its statements, each a line or a block of them, and the number
/// it answers with. It takes a number `k`, 0 when it runs.
#[derive(Clone, Debug)]
struct Steps {
    lines: Vec<String>,
    answer: String,
}

impl Steps {
    fn source(&self, name: &str) -> String {
        let mut out = format!("def {name} (k: Nat): {{State Game}} Nat :=\n");
        for line in &self.lines {
            for line in line.lines() {
                out.push_str("  ");
                out.push_str(line);
                out.push('\n');
            }
        }
        out.push_str(&format!("  {}\n", self.answer));
        out
    }

    /// The program as the definition `name`, and `main` that runs it.
    fn with_main(&self, name: &str, main: &str) -> String {
        format!(
            "\n{}\ndef {main} (): {{IO}} () :=\n  let args := IO.args ()\n  \
             let (after, n) := State.run (start ({SIZE} + args.length)) (() => {name} args.length)\n  \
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
#[derive(Clone, Default)]
struct Names {
    games: Vec<String>,
    arrays: Vec<String>,
    functions: Vec<String>,
    tools: Vec<String>,
    numbers: Vec<String>,
    /// Games made here, that no state has held.
    fresh: Vec<String>,
    made: usize,
}

/// Each line of `lines` on a line of its own, indented by `by`.
fn indented<'l>(lines: impl Iterator<Item = &'l String>, by: &str) -> String {
    (lines.flat_map(|line| line.lines()))
        .map(|line| format!("\n{by}{line}"))
        .collect()
}

struct Maker {
    rng: Rng,
    names: Names,
    /// Whether it may loop, and whether it may read arrays or games whole.
    loops: bool,
    whole: bool,
    /// Whether it may have statements in arms, and call functions that change
    /// the state.
    arms: bool,
    calls: bool,
    /// Whether it may change games that no state holds ([`Self::pure_change`]).
    pure: bool,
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
        if self.calls && self.rng.chance(25) {
            let games = self.names.games.clone();
            let functions = self.names.functions.clone();
            let call = match self.rng.below(11) {
                7 => Some(format!("markDeep {n}")),
                8 => Some(format!("markDeeper {n}")),
                9 => Some("swapDeep ()".to_string()),
                10 => Some(format!("swapAndMark {n}")),
                0 => (self.one_of(&games)).map(|g| format!("markFrom {g} {n}")),
                1 => (self.one_of(&functions)).map(|f| format!("markBy {f} {n}")),
                2 => (self.one_of(&games)).map(|g| format!("State.modify (setFrom {g})")),
                3 => Some(format!("State.modify (setTo {n})")),
                4 => Some("swap ()".to_string()),
                5 => Some("State.modify Game.swap".to_string()),
                _ => None,
            };
            return call.unwrap_or_else(|| format!("mark {n}"));
        }
        let change = match self.rng.below(11) {
            0..=3 => format!("{{ g | cells = g.cells.set 1 {n} }}"),
            4 => format!("{{ g | cells = g.cells.push {n} }}"),
            5 => format!("{{ g | more = g.more.set 1 {n} }}"),
            6 => format!("{{ g | cells = g.cells.set 1 {n}, more = g.more.set 0 2 }}"),
            7 => format!("{{ g | turn = {n} }}"),
            10 => "{ g | cells = g.more, more = g.cells }".to_string(),
            8 => format!("if g.turn == 3 then {{ g | cells = g.cells.set 0 {n} }} else g"),
            _ => format!("{{ g | cells = Array.replicate 5 {n} }}"),
        };
        format!("State.modify (g => {change})")
    }

    /// A number that reads what has been named since `names`, if anything.
    fn named_since(&self, names: &Names) -> Option<String> {
        let last = |now: &[String], then: &[String]| now.get(then.len()).cloned();
        last(&self.names.games, &names.games)
            .map(|g| format!("{g}.turn"))
            .or_else(|| last(&self.names.arrays, &names.arrays).map(|a| format!("({a}.getOr 1 0)")))
            .or_else(|| last(&self.names.functions, &names.functions).map(|f| format!("({f} 2)")))
            .or_else(|| last(&self.names.tools, &names.tools).map(|t| format!("({t}.plus 2)")))
            .or_else(|| last(&self.names.numbers, &names.numbers))
    }

    /// A block of one or two statements, each line indented by `by`, that ends
    /// with `end`; what it names is in scope only there. It uses what it names:
    /// a state read in an arm and never used is held after the `match`, and
    /// nothing says so.
    fn block(&mut self, depth: usize, by: &str, end: Option<&str>) -> String {
        let names = self.names.clone();
        let mut lines = Vec::new();
        if self.rng.chance(40) {
            let statement = self.statement(depth);
            // A `match` or an `if` that isn't an arm's last line may be refused
            // (E-UNSOLVED).
            let last = statement.contains('\n') && !statement.starts_with("let");
            if last && end.is_none() {
                return indented([statement].iter(), by);
            }
            if !last {
                lines.push(statement);
            }
        }
        lines.push(match (self.named_since(&names), self.rng.below(5)) {
            (Some(n), _) => format!("State.modify (g => {{ g | cells = g.cells.set 1 {n} }})"),
            (None, 0) if end.is_none() => "()".to_string(),
            _ => self.change(),
        });
        lines.extend(end.map(str::to_string));
        let made = self.names.made;
        self.names = Names { made, ..names };
        indented(lines.iter(), by)
    }

    /// A new game, or a call that is given one twice, or parts of it, and
    /// changes an array of it: a copy where something still holds it.
    fn pure_change(&mut self) -> String {
        let made = self.names.fresh.clone();
        let Some(m) = self.one_of(&made).filter(|_| self.rng.chance(75)) else {
            let name = self.fresh("made");
            self.names.fresh.push(name.clone());
            return format!("let {name} := start (k + {SIZE})");
        };
        let n = self.rng.below(3);
        let call = match self.rng.below(9) {
            0..=2 => format!("(pick {n} {m} {m})"),
            3 => format!("(pickLate {n} {m} {m})"),
            4 => format!("(pick {n} {{ {m} | turn = {n} }} {m})"),
            5 => format!("(setFrom {m} {m})"),
            6 => format!("(pickSame {n} {m})"),
            7 => format!("{{ {m} | cells = pickArray {n} {m}.cells {m}.cells }}"),
            _ => format!("{{ {m} | cells = pickArray {n} {m}.more {m}.cells }}"),
        };
        if self.rng.chance(50) {
            let name = self.fresh("made");
            self.names.fresh.push(name.clone());
            return format!("let {name} := {call}");
        }
        let name = self.fresh("n");
        self.names.numbers.push(name.clone());
        let read = self
            .rng
            .pick(&[".turn", ".cells.getOr 1 0", ".more.getOr 1 0"]);
        format!("let {name}: Nat := {call}{read}")
    }

    /// A number that the optimiser can't work out: a `match` on a constant
    /// leaves one of its arms, and what the others use is then never used.
    fn unknown(&mut self) -> String {
        format!("(k + {})", self.number())
    }

    /// A `match` whose arms change the state and answer with `end`, if given.
    fn matching(&mut self, depth: usize, end: Option<&str>) -> String {
        let of = self.unknown();
        let one = self.fresh("m");
        let (of, first, second) = if self.rng.chance(50) {
            (format!("(some {of})"), format!("Some {one}"), "None".into())
        } else {
            (of, "Zero".into(), format!("Succ {one}"))
        };
        let (a, b) = (
            self.block(depth, "    ", end),
            self.block(depth, "    ", end),
        );
        format!("match {of} with\n  | {first} =>{a}\n  | {second} =>{b}")
    }

    /// A statement, with others in its arms at most `depth` deep.
    fn statement(&mut self, depth: usize) -> String {
        let games = self.names.games.clone();
        if self.arms && depth > 0 && self.rng.chance(30) {
            return match self.rng.below(4) {
                0 => {
                    let made = self.matching(depth - 1, Some("1"));
                    let name = self.fresh("n");
                    self.names.numbers.push(name.clone());
                    format!("let {name}: Nat := {made}")
                }
                1 => {
                    let of = self.unknown();
                    let then = self.block(depth - 1, "  ", None);
                    let other = self.block(depth - 1, "  ", None);
                    format!("if {of} > 2 then{then}\nelse{other}")
                }
                _ => self.matching(depth - 1, None),
            };
        }
        if self.pure && self.rng.chance(30) {
            return self.pure_change();
        }
        match self.rng.below(20) {
            0 if self.calls && self.rng.chance(30) => {
                let name = self.fresh("cells");
                self.names.arrays.push(name.clone());
                format!("let {name} := cellsNow ()")
            }
            0..=1 => {
                let name = self.fresh("old");
                self.names.games.push(name.clone());
                let read = if self.calls && self.rng.chance(50) {
                    "now ()"
                } else {
                    "State.get ()"
                };
                format!("let {name} := {read}")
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
    let (arms, calls) = (rng.chance(50), rng.chance(40));
    let pure = rng.chance(30);
    let count = 2 + rng.below(6);
    let mut maker = Maker {
        rng,
        names: Names::default(),
        loops,
        whole,
        arms,
        calls,
        pure,
    };
    maker.names.games.push("old".into());
    let mut lines = vec!["let old := State.get ()".to_string()];
    lines.extend((0..count).map(|_| maker.statement(2)));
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
const SWAP: &str = "State.modify (g => { g | cells = g.more, more = g.cells })";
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

/// A change in the arm of a `match`, or made by a function called, is warned of
/// like one written beside the read, once each (SW-9246).
#[test]
fn changes_in_arms_and_by_calls_are_warned_of() {
    let arm =
        |change: &str| format!("match some old.turn with\n  | Some n => {change}\n  | None => ()");
    let (set, reads) = (arm(SET), arm(SET_OLD_TURN));
    let nested = arm(
        "match n with\n    | Zero => ()\n    | Succ m => State.modify (g => { g | cells = g.cells.set m old.turn })",
    );
    let read_first = arm(
        "\n    let turn := old.turn\n    State.modify (g => { g | cells = g.cells.set 1 turn })",
    );
    let bound = "let m: Nat := match some old.turn with\n  | Some n =>\n    State.modify (g => { g | cells = g.cells.set 1 (old.turn + n) })\n    n\n  | None => 1";
    let taken = "match old with\n  | { cells, more, turn } => State.modify (g => { g | cells = g.cells.set 1 (cells.getOr 0 turn) })";
    let rows: [(&[&str], u64, usize); 17] = [
        (&[&reads], 1, 1),
        (&[&nested], 1, 1),
        (&[bound], 1, 1),
        (&[taken], 1, 1),
        (&[&read_first], 0, 0),
        (&[&set], 0, 0),
        (&[&set, SET_OLD_TURN], 1, 2),
        (&["mark 1", SET_OLD_TURN], 1, 1),
        (&["markFrom old 1"], 1, 1),
        (&["markBy (addTurn old) 1"], 1, 1),
        (&["State.modify (setTo 1)", "mark 1", SET_OLD_TURN], 1, 1),
        // A state read and never used isn't held (SW-9258), but one put back
        // is taken to be, though only the state holds it then.
        (&["let more := State.get ()", "mark 1"], 0, 0),
        (&["State.put old", "mark 1"], 0, 1),
        // Two calls in one body are two places.
        (
            &[
                "mark 1",
                "let more := State.get ()",
                "mark 2",
                "State.modify (g => { g | cells = g.cells.set 1 (old.turn + more.turn) })",
            ],
            2,
            2,
        ),
        // The next two change what `old` still holds, moved from `cells`.
        (&[SET, SWAP, SET_OLD_TURN], 2, 2),
        (&[SET, "swap ()", SET_OLD_TURN], 2, 2),
        (&[SET, "State.modify Game.swap", SET_OLD_TURN], 2, 2),
    ];
    check_rows(&rows);
}

/// A change several calls away, one of a state that a function called read and
/// handed back, and one by a function that is worked out first (SW-9256).
#[test]
fn changes_and_reads_several_calls_away_are_warned_of() {
    let rows: [(&[&str], u64, usize); 7] = [
        (&["markDeep 1", SET_OLD_TURN], 1, 1),
        // What a function that calls itself leaves in the state isn't
        // worked out, so the second change is warned of as well.
        (&["markDeeper 2", SET_OLD_TURN], 1, 2),
        // What `old` holds as `cells` has moved, and is changed after.
        (&[SET, "swapDeep ()", SET_OLD_TURN], 2, 2),
        (&[SET, "swapAndMark 1", SET_OLD_TURN], 2, 2),
        (&["let more := now ()", "mark more.turn"], 0, 0),
        (&["let more := now ()", "mark 1", "mark more.turn"], 1, 1),
        (
            &[
                "State.modify (setTo ([1, 2].map (i => i + 1)).length)",
                "mark old.turn",
            ],
            1,
            1,
        ),
    ];
    check_rows(&rows);
}

/// An old state put back in an arm, or by a function called, is what the handler
/// holds from then on, also where something else holds it all through the call
/// (SW-9307).
#[test]
fn a_state_put_back_in_an_arm_or_by_a_call_is_known_to_be_old() {
    let put = "match n with\n  | Zero => ()\n  | Succ m => State.put old";
    let put_below = "match n with\n  | Zero => ()\n  | Succ m => match m with\n    | Zero => State.put old\n    | Succ _ => ()";
    let counted = "let n := old.turn - 2";
    let all_new = "State.modify (g => start 5)";
    let old_f = "let f: Nat → Nat := (i: Nat) => i + old.turn";
    let set_f = "State.modify (g => { g | cells = g.cells.set 1 (f 2) })";
    let from_old = "match n with\n  | Zero => ()\n  | Succ m => State.modify (setFrom old)";
    let rows: [(&[&str], u64, usize); 11] = [
        // A function that only reads the old state gives nothing of it back.
        (&[SET, "State.modify (setFrom old)", SET_OLD_TURN], 1, 1),
        (&[counted, SET, from_old, SET_OLD_TURN], 1, 1),
        (&[counted, SET, old_f, put, set_f], 2, 2),
        (&[counted, SET, old_f, put_below, set_f], 2, 2),
        (&[SET, "putBack old", SET_OLD_TURN], 2, 2),
        (&[SET, "putBackDeep old", SET_OLD_TURN], 2, 2),
        (&[SET, "putBackLate 2 old", SET_OLD_TURN], 2, 2),
        // Where the whole of it was new before.
        (&[counted, all_new, put, SET_OLD_TURN], 1, 1),
        (&[all_new, "putBack old", SET_OLD_TURN], 1, 1),
        // Given only to be read, and the change after it is in place.
        (&[SET, "markFrom old 1", SET_OLD_TURN], 1, 1),
        (&[all_new, "markOften 2", SET_OLD_TURN], 0, 0),
    ];
    check_rows(&rows);
}

/// A value given twice to a function is copied where the function reads one
/// after it changes the other, or the caller uses it again (SW-9258).
#[test]
fn a_value_given_twice_is_warned_of_where_it_is_copied() {
    let made = "let made := start (k + 1000)";
    let rows: [(&[&str], u64, usize); 5] = [
        (&[made, "mark (pick 2 made made).turn"], 0, 0),
        (&[made, "mark (pickSame 2 made).turn"], 0, 0),
        (&[made, "mark (pickLate 2 made made).turn"], 1, 1),
        (
            &[
                made,
                "let n := (pickSame 2 made).turn",
                "mark (n + made.cells.size)",
            ],
            1,
            1,
        ),
        (
            &[
                made,
                "let n := (pick 2 made made).turn",
                "mark (n + made.cells.size)",
            ],
            1,
            1,
        ),
    ];
    check_rows(&rows);
}

/// A function that has captured what was read, and gives nobody an array, puts
/// nothing back into the state (SW-9247).
#[test]
fn a_function_of_numbers_puts_no_state_back() {
    let rows: [(&[&str], u64, usize); 3] = [
        (
            &[
                SET,
                "let f: Nat → Nat := addTurn old",
                "State.modify (g => { g | cells = g.cells.set 1 (f 2) })",
            ],
            1,
            1,
        ),
        (
            &[
                SET,
                "let tools: Tools := { plus = readCell old, tag = 1 }",
                "State.modify (g => { g | cells = g.cells.set 1 (tools.plus 2) })",
            ],
            1,
            1,
        ),
        (
            &[
                SET,
                "let f: Nat → Game := (i: Nat) => old",
                "State.put (f 1)",
                SET_OLD_TURN,
            ],
            2,
            2,
        ),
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
