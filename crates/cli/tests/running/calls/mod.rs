//! Every way to call a function that performs, in every place a call can
//! stand (SW-9305). A call runs once, where it is written (docs/syntax.md,
//! "Blocks" and "Abilities"), and whether one performs is judged from its
//! shape before it is elaborated (`may_perform` and `computed_head` in
//! `crates/elab/src/effects.rs`), so a shape that nobody thought of runs at
//! each use of a `let`'s name, or not at all, or is refused.
//!
//! - `ways.txt` has the ways to call: each emits `call` once and gives 14.
//!   Those with `four ()` emit `argument` before it.
//! - `places.txt` has the places, `@` standing for the call, and what each
//!   means, with the plain call by name under a `let` of a written type.
//!   Something else is emitted between the call and the uses of its value.
//! - `known.txt` has the cells that do something else: those that
//!   docs/syntax.md says do, in its words, and the faults, each with its
//!   ticket. A cell listed there that does what its place means fails the
//!   test, so the list can only shrink.
//!
//! A cell is one definition; `main` prints what each emits and gives, on the
//! machine. In a `test` nothing can be emitted: there a call fails, and so must
//! the test. The quick tier takes the places marked `*` with every way, and
//! every place with the ways marked `*`; the broad tier takes every cell. A
//! run prints a table of the cells that differ, by the ways that differ alike.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use stitchwort_cli::driver::{Cache, Outcome, Session, Tier, tier, with_stack};
use stitchwort_cli::render::render;
use stitchwort_syntax::Severity;

const PRELUDE: &str = include_str!("prelude.sw");
const WAYS: &str = include_str!("ways.txt");
const PLACES: &str = include_str!("places.txt");
const KNOWN: &str = include_str!("known.txt");

/// Runs a cell and prints its name and what it did.
const SHOWN: &str = r#"
def rolled (body: () → {Roll, Emit Text} Nat): {Emit Text} Nat :=
  handle body () with
    | return x => x
    | roll n, k => (Emit.emit "call"; k (n * 3 + 2))

def shown (name: Text) (body: () → {Roll, Emit Text} Nat): {IO} () :=
  let (said, value) := Emit.toList (() => rolled body)
  IO.print "${name}: ${said} ${value}"
"#;

const STACK: usize = 256 * 1024 * 1024;
/// Cells in one program: each session loads the library again, and a program
/// with a refusal nobody listed is checked twice.
const PER_PROGRAM: usize = 1500;
/// Lines of one function that prints: a block nests with each line.
const PER_BLOCK: usize = 50;

struct Way {
    group: &'static str,
    /// `setup; call`.
    name: String,
    setup: &'static str,
    call: &'static str,
    quick: bool,
}

/// What the lines of a place mean.
enum Means {
    /// These, with the plain call under a `let`.
    Lines(Vec<&'static str>),
    /// Nothing: no call that performs may stand there.
    Refused,
    /// The lines are a `test`'s, and it fails, since the call does.
    Fails,
}

struct Place {
    name: &'static str,
    lines: Vec<&'static str>,
    means: Means,
    quick: bool,
}

/// A paragraph of `known.txt`: every one of `ways` differs in every one of
/// `places`.
struct Known {
    title: &'static str,
    places: Vec<&'static str>,
    ways: Vec<&'static str>,
}

/// `text` without a leading `*`, and whether it had one.
fn starred(text: &'static str) -> (&'static str, bool) {
    match text.strip_prefix('*') {
        Some(rest) => (rest, true),
        None => (text, false),
    }
}

fn ways() -> Vec<Way> {
    let lines = (WAYS.lines()).filter(|l| !l.is_empty() && !l.starts_with('#'));
    lines
        .map(|line| {
            let (line, quick) = starred(line);
            let mut parts = line.splitn(3, '|');
            let mut part = || parts.next().expect("group|setup|call");
            let (group, setup, call) = (part(), part(), part());
            let name = match setup {
                "" => call.to_string(),
                setup => format!("{setup}; {call}"),
            };
            Way {
                group,
                name,
                setup,
                call,
                quick,
            }
        })
        .collect()
}

fn places() -> Vec<Place> {
    let paragraphs = PLACES.split("## ").skip(1);
    paragraphs
        .map(|paragraph| {
            let (name, rest) = paragraph.split_once('\n').expect("a name");
            let (lines, means) = rest.split_once("---\n").expect("what it means");
            let (name, quick) = starred(name);
            Place {
                name,
                lines: lines.lines().collect(),
                means: match means.trim_end() {
                    "REFUSED" => Means::Refused,
                    "FAILS" => Means::Fails,
                    lines => Means::Lines(lines.lines().collect()),
                },
                quick,
            }
        })
        .collect()
}

fn known() -> Vec<Known> {
    let paragraphs = KNOWN.split("## ").skip(1);
    paragraphs
        .map(|paragraph| {
            let (title, rest) = paragraph.split_once('\n').expect("a title");
            let (places, ways) = rest.split_once("--- ways\n").expect("its ways");
            let (_, places) = places.split_once("--- places\n").expect("its places");
            let listed = |lines: &'static str| lines.lines().filter(|l| !l.is_empty()).collect();
            Known {
                title,
                places: listed(places),
                ways: listed(ways),
            }
        })
        .collect()
}

/// What a cell did, or was to do.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Did {
    /// The code of its error.
    Refused(String),
    /// What it emitted, and the number it gave.
    Said(String),
    /// Whether it failed, of a `test`.
    Failed(bool),
}

/// How what a cell did differs from what was `wanted`; `None` if it doesn't.
fn difference(did: &Did, wanted: &Did) -> Option<String> {
    let calls = |text: &str| text.matches("\"call\"").count();
    match (did, wanted) {
        (Did::Refused(_), Did::Refused(_)) => None,
        (did, wanted) if did == wanted => None,
        (Did::Refused(code), _) => Some(format!("refused, {code}")),
        (_, Did::Refused(_)) => Some("accepted".into()),
        (Did::Said(did), Did::Said(wanted)) => Some(match (calls(did), calls(wanted)) {
            (0, 1..) => "not run".into(),
            (ran, want) if ran != want => format!("run {ran} times, not {want}"),
            _ => "run elsewhere".into(),
        }),
        _ => Some("not run".into()),
    }
}

/// `call`, in brackets if an operator stands outside any in it.
fn bracketed(call: &str) -> String {
    let mut depth = 0;
    let mut loose = false;
    for (at, c) in call.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '|' if depth == 0 => loose |= call[at..].starts_with("|>"),
            _ => {}
        }
    }
    if loose {
        format!("({call})")
    } else {
        call.into()
    }
}

/// `lines` under `setup`, indented, with the call in its place.
fn body(lines: &[&str], setup: &str, call: &str) -> String {
    let mut text = String::new();
    for line in [setup].iter().filter(|l| !l.is_empty()).chain(lines) {
        let line = match *line {
            "PLAIN" => "let v: Nat := whole 3 4".to_string(),
            line => line.replace('@', call).replace('#', &bracketed(call)),
        };
        let _ = writeln!(text, "  {line}");
    }
    text
}

struct Cell {
    name: String,
    text: String,
}

/// A cell that emits.
fn definition(name: String, body: &str) -> Cell {
    let text = format!(
        "def {name} (quiet: Bool) (given: Nat → {{Emit Text}} Nat) \
         (givenTwo: Nat → Nat → {{Emit Text}} Nat): {{Roll, Emit Text}} Nat :=\n  \
         Emit.emit \"before\"\n{body}"
    );
    Cell { name, text }
}

/// A cell that is a `test`, in the program of [`failing`].
fn test_cell(name: String, body: &str) -> Cell {
    let text = format!(
        "test \"{name}\" :=\n  let quiet := False\n  \
         let given: Nat → {{Fail}} Nat := whole 3\n  \
         let givenTwo: Nat → Nat → {{Fail}} Nat := whole\n{body}"
    );
    Cell {
        name,
        text: failing(&text),
    }
}

/// `text` with calls that fail where they would emit `call`.
fn failing(text: &str) -> String {
    text.replace("Emit.emit \"call\"", "Fail.fail [a := ()] \"call\"")
        .replace("Emit.emit \"argument\"", "()")
        .replace("Emit.emit \"after\"", "()")
        .replace("Emit.emit \"noted\"", "()")
        .replace("{Emit Text}", "{Fail}")
}

/// Checks `start`, `cells` and what `end` gives for them as one program, and
/// again without those refused, which are noted in `did`. The session, with
/// the cells accepted; `None` if there are none.
fn checked<'a>(
    start: &str,
    mut cells: Vec<&'a Cell>,
    end: impl Fn(&[&Cell]) -> String,
    did: &mut BTreeMap<&'a str, Did>,
) -> Option<(Session, Vec<&'a Cell>)> {
    while !cells.is_empty() {
        let mut text = start.to_string();
        let mut ends = Vec::new();
        for cell in &cells {
            text.push('\n');
            text.push_str(&cell.text);
            ends.push((text.len(), cell.name.as_str()));
        }
        text.push_str(&end(&cells));
        let mut session = Session::for_stack(STACK);
        session.use_test_library();
        let Err(diagnostics) = session.load("calls.sw", &text) else {
            return Some((session, cells));
        };
        let mut refused = BTreeMap::new();
        for d in (diagnostics.iter()).filter(|d| d.severity == Severity::Error) {
            let at = d
                .labels
                .first()
                .map_or(0, |label| label.span.start as usize);
            let cell = ends.iter().find(|(end, _)| at < *end);
            let Some((_, name)) = cell.filter(|_| at >= start.len()) else {
                panic!(
                    "not a cell's error:\n{}",
                    render(&session.sources, d, false)
                );
            };
            refused.entry(*name).or_insert(d.code);
        }
        assert!(!refused.is_empty(), "refused without an error");
        cells.retain(|cell| match refused.get(cell.name.as_str()) {
            Some(code) => {
                did.insert(&cell.name, Did::Refused(code.to_string()));
                false
            }
            None => true,
        });
    }
    None
}

/// A `main` that prints what each of `cells` does.
fn main_of(cells: &[&Cell]) -> String {
    let mut text = String::new();
    let blocks = cells.chunks(PER_BLOCK);
    let count = blocks.len();
    for (i, block) in blocks.enumerate() {
        let _ = writeln!(text, "\ndef block{i} (): {{IO}} () :=");
        for Cell { name, .. } in block {
            let _ = writeln!(
                text,
                "  shown \"{name}\" (() => {name} False (whole 3) whole)"
            );
        }
    }
    text.push_str("\ndef main (): {IO} () :=\n");
    for i in 0..count {
        let _ = writeln!(text, "  block{i} ()");
    }
    text
}

fn run_definitions<'a>(cells: &'a [Cell], did: &mut BTreeMap<&'a str, Did>) {
    let start = format!("{PRELUDE}{SHOWN}");
    let accepted = checked(&start, cells.iter().collect(), main_of, did);
    let Some((mut session, cells)) = accepted else {
        return;
    };
    let main = (session.main()).unwrap_or_else(|d| panic!("no `main`: {d:?}"));
    let mut output = Vec::new();
    if let Err(e) = session.run_main_fast(&main, &mut &b""[..], &mut output) {
        panic!("the program stopped: {e:?}");
    }
    let output = String::from_utf8(output).expect("text");
    let lines: BTreeMap<_, _> = (output.lines().filter_map(|l| l.split_once(": "))).collect();
    for cell in cells {
        let said = lines[cell.name.as_str()].to_string();
        did.insert(&cell.name, Did::Said(said));
    }
}

fn run_tests<'a>(cells: &'a [Cell], did: &mut BTreeMap<&'a str, Did>) {
    let start = failing(PRELUDE);
    let accepted = checked(&start, cells.iter().collect(), |_| String::new(), did);
    let Some((session, cells)) = accepted else {
        return;
    };
    let results = session.run_tests_fast(&Cache::disabled());
    let failed: BTreeMap<_, _> = (results.iter())
        .map(|result| (result.name.as_str(), result.outcome == Outcome::Failed))
        .collect();
    for cell in cells {
        did.insert(&cell.name, Did::Failed(failed[cell.name.as_str()]));
    }
}

/// The cells that `known.txt` lists, with the title of the paragraph each is
/// in. Panics if a name there is of nothing, or a cell is listed twice.
fn listed(ways: &[Way], places: &[Place]) -> BTreeMap<(usize, usize), &'static str> {
    let mut all = BTreeMap::new();
    for known in known() {
        for named in &known.places {
            let place = (places.iter().position(|p| p.name == *named))
                .unwrap_or_else(|| panic!("known.txt: no place is called `{named}`"));
            for named in &known.ways {
                let of: Vec<usize> = (ways.iter().enumerate())
                    .filter(|(_, way)| ["every", way.group, &way.name].contains(named))
                    .map(|(i, _)| i)
                    .collect();
                assert!(!of.is_empty(), "known.txt: no way is called `{named}`");
                for way in of {
                    if let Some(before) = all.insert((place, way), known.title) {
                        panic!(
                            "known.txt lists `{}` in `{}` under `{before}` and `{}`",
                            ways[way].name, places[place].name, known.title
                        );
                    }
                }
            }
        }
    }
    all
}

/// The ways that differ, those that do in the same places together.
fn table(differ: &BTreeMap<(usize, usize), String>, ways: &[Way], places: &[Place]) -> String {
    let mut by_way: BTreeMap<usize, BTreeMap<&str, Vec<&str>>> = BTreeMap::new();
    for ((place, way), how) in differ {
        let of = by_way.entry(*way).or_default().entry(how).or_default();
        of.push(places[*place].name);
    }
    let mut alike: BTreeMap<_, Vec<&str>> = BTreeMap::new();
    for (way, how) in by_way {
        alike.entry(how).or_default().push(&ways[way].name);
    }
    let mut text = String::new();
    for (how, names) in alike {
        for name in names {
            let _ = writeln!(text, "{name}");
        }
        for (how, at) in how {
            let _ = writeln!(text, "    {how} ({}): {}", at.len(), at.join(" / "));
        }
    }
    text
}

#[test]
fn every_way_to_call_runs_once_where_it_is_written() {
    let (ways, places) = (ways(), places());
    let names: BTreeSet<_> = ways.iter().map(|w| &w.name).collect();
    assert_eq!(names.len(), ways.len(), "ways.txt has a way twice");
    let names: BTreeSet<_> = places.iter().map(|p| p.name).collect();
    assert_eq!(names.len(), places.len(), "places.txt has a place twice");
    let listed = listed(&ways, &places);
    let every = matches!(tier(), Tier::Broad | Tier::All);
    let mut chosen = Vec::new();
    for (p, place) in places.iter().enumerate() {
        for (w, way) in ways.iter().enumerate() {
            // A test has no handler for `Roll`.
            let stands = !(matches!(place.means, Means::Fails) && way.group == "operation");
            if stands && (every || place.quick || way.quick) {
                chosen.push((p, w));
            }
        }
    }

    // Those that may be refused are apart, so that the others are checked once.
    let (mut sure, mut doubtful, mut tests) = (Vec::new(), Vec::new(), Vec::new());
    for (p, place) in places.iter().enumerate() {
        if let Means::Lines(plain) = &place.means {
            sure.push(definition(format!("p{p}"), &body(plain, "", "")));
        }
    }
    for &(p, w) in &chosen {
        let (place, way) = (&places[p], &ways[w]);
        let name = format!("p{p}w{w}");
        let body = body(&place.lines, way.setup, way.call);
        match place.means {
            Means::Fails => tests.push(test_cell(name, &body)),
            Means::Lines(_) if !listed.contains_key(&(p, w)) => sure.push(definition(name, &body)),
            _ => doubtful.push(definition(name, &body)),
        }
    }
    let mut did = BTreeMap::new();
    with_stack(STACK, || {
        for cells in (sure.chunks(PER_PROGRAM)).chain(doubtful.chunks(PER_PROGRAM)) {
            run_definitions(cells, &mut did);
        }
        for cells in tests.chunks(PER_PROGRAM) {
            run_tests(cells, &mut did);
        }
    });

    let mut differ = BTreeMap::new();
    for &(p, w) in &chosen {
        let wanted = match places[p].means {
            Means::Refused => Did::Refused(String::new()),
            Means::Fails => Did::Failed(true),
            Means::Lines(_) => match &did[format!("p{p}").as_str()] {
                Did::Said(said) if ways[w].call.contains("four ()") => {
                    Did::Said(said.replace("\"call\"", "\"argument\", \"call\""))
                }
                Did::Said(said) => Did::Said(said.clone()),
                other => panic!("the plain call in `{}`: {other:?}", places[p].name),
            },
        };
        if let Some(how) = difference(&did[format!("p{p}w{w}").as_str()], &wanted) {
            differ.insert((p, w), how);
        }
    }
    println!(
        "{} ways, {} places: {} cells tried, {} differ\n\n{}",
        ways.len(),
        places.len(),
        chosen.len(),
        differ.len(),
        table(&differ, &ways, &places)
    );
    let mut wrong = String::new();
    for &(p, w) in &chosen {
        let (place, way) = (places[p].name, &ways[w].name);
        match (listed.get(&(p, w)), differ.get(&(p, w))) {
            (None, Some(how)) => {
                let _ = writeln!(wrong, "`{way}` in `{place}`: {how}");
            }
            (Some(title), None) => {
                let _ = writeln!(
                    wrong,
                    "`{way}` in `{place}` is right now: take it out of known.txt, `{title}`"
                );
            }
            _ => {}
        }
    }
    assert!(
        wrong.is_empty(),
        "a call should run once, where it is written, as the plain call by name does \
         (crates/cli/tests/running/calls/mod.rs):\n{wrong}"
    );
}
