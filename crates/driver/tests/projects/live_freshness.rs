//! What the editor's live checks publish stays fresh, and a check that
//! panics leaves the session as it found it (SW-1922; the code review's
//! L5, L6 and L7).

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::live::{LiveFile, LiveProject, Progress};

// The stack of the check cache's tests: with it, and with navigation, `task
// test:warm` has filled the test std cache.
use crate::check_cache::STACK;

const ALPHA: &str = "namespace Alpha

--| Uses [`Beta.foo`].
def one: Nat := 1
";

const BETA_FOO: &str = "namespace Beta

def foo: Nat := 2
";

const BETA_BAR: &str = "namespace Beta

def bar: Nat := 2
";

fn session() -> Session {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    session
}

fn warnings_of(live: &mut LiveProject, path: &str) -> Vec<String> {
    live.answers()
        .into_iter()
        .filter(
            |(place, _)| matches!(place, stitchwort_driver::live::Place::Program(p) if p == path),
        )
        .flat_map(|(_, file)| file.diagnostics)
        .filter(|d| d.code == "W-DOC-LINK")
        .map(|d| d.message)
        .collect()
}

/// L5: a namespace that isn't checked again (it comes before the edited
/// one) must show a doc-link warning for a name the edit removed, and not
/// keep one for a name the edit brought back.
#[test]
fn doc_link_warnings_follow_names_changed_in_a_later_namespace() {
    with_stack(STACK, || {
        let files = BTreeMap::from([
            ("src/Alpha/Alpha.sw".to_string(), ALPHA.to_string()),
            ("src/Beta/Beta.sw".to_string(), BETA_FOO.to_string()),
        ]);
        let mut live = LiveProject::new(session(), "fresh", Some("{}".to_string()), files);
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        let path = "src/Alpha/Alpha.sw";
        assert_eq!(warnings_of(&mut live, path), Vec::<String>::new());

        live.set_text("src/Beta/Beta.sw", Some(BETA_BAR.to_string()));
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        assert_eq!(
            warnings_of(&mut live, path),
            ["the doc link `Beta.foo` names nothing"]
        );

        live.set_text("src/Beta/Beta.sw", Some(BETA_FOO.to_string()));
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        assert_eq!(warnings_of(&mut live, path), Vec::<String>::new());
    })
}

/// While a file is half typed, one that imports everything from it still has
/// the names that parsed, so its own answers don't change until it uses the
/// declaration being typed (SW-8831).
#[test]
fn a_half_typed_file_keeps_its_names_for_an_import_of_everything() {
    let typed = "namespace Typed\n\ntype Short =\n  | MkShort (missing: Nat)\n\n\
                 def Short.twice (s: Short): Nat := s.missing + s.missing\n\n\
                 def value: Nat := 1\n\ndef last (n: Nat): Nat := n\n";
    let other = "namespace Other\n\ndef next: Nat := 6\n";
    let user = "namespace User\n\nimport Other (..)\nimport Typed (..)\n\n\
                def a (s: Short): Nat := s.missing + s.twice + next\n\n\
                def b: Nat := last value\n\ntheorem c: b = 1 := byComputing\n";
    with_stack(STACK, || {
        let files = BTreeMap::from([
            ("src/Typed.sw".to_string(), typed.to_string()),
            ("src/Other.sw".to_string(), other.to_string()),
            ("src/User.sw".to_string(), user.to_string()),
        ]);
        let config = Some("sources: [src]\n".to_string());
        let mut live = LiveProject::new_loading_on_demand(session(), "half", config, files);
        let mut told = |text: String| -> Vec<String> {
            live.set_text("src/Typed.sw", Some(text));
            while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
            (live.answers().into_iter())
                .filter(|(place, _)| {
                    matches!(place, stitchwort_driver::live::Place::Program(p) if p == "src/User.sw")
                })
                .flat_map(|(_, file)| file.diagnostics)
                .map(|d| format!("{} {}", d.code, d.message))
                .collect()
        };
        let nothing = Vec::<String>::new();
        assert_eq!(told(typed.to_string()), nothing);
        // A declaration being added at the end.
        for more in ["def new", "def new (n: Nat", "def new (n: Nat): Nat := n +"] {
            let now = told(format!("{typed}\n{more}\n"));
            assert_eq!(now, nothing, "{more}");
        }
        // One that `User` uses, and one that is called as another it uses.
        assert_eq!(
            told(typed.replace("value: Nat", "value: Na (")),
            [
                "E-USES-FAILED `value` has an error, so 2 declarations here can't be checked \
              until it's fixed"
            ]
        );
        assert_eq!(
            told(format!("{typed}\ndef next\n")),
            ["E-AMBIGUOUS `next` could mean `Other.next` or `Typed.next`"]
        );
        assert_eq!(told(typed.to_string()), nothing);
    })
}

/// L6: warnings in the session before the file's mark aren't the file's.
#[test]
fn a_file_is_published_only_the_warnings_it_made() {
    with_stack(STACK, || {
        let mut session = session();
        session
            .load("before.sw", "--| See [`nothere`].\ndef b: Nat := 1\n")
            .expect("checks");
        assert!(!session.warnings.is_empty(), "a warning from before");
        let mut live = LiveFile::new(session, "now.sw", "def a: Nat := 1\n".to_string(), None);
        live.step().expect("not cancelled");
        assert_eq!(live.session.warnings.len(), 1, "the earlier warning stays");
        let shown: Vec<String> = live
            .answers()
            .into_values()
            .flat_map(|file| file.diagnostics)
            .map(|d| d.message)
            .collect();
        assert_eq!(shown, Vec::<String>::new());
    })
}

/// SW-7221: a search from a file that panics doesn't leave the flag
/// watched either.
#[test]
fn a_panicking_search_stops_watching_the_cancel_flag() {
    with_stack(STACK, || {
        let mut session = session();
        let flag = session.cancel_flag();
        stitchwort_driver::search_in::panic_hook::arm();
        let panicked = catch_unwind(AssertUnwindSafe(|| {
            let _ = session.search_in_text(
                "a.sw",
                "def a: Nat := 1\n",
                "_ = _",
                &stitchwort_driver::search::Options::default(),
            );
        }));
        assert!(panicked.is_err());
        flag.store(true, std::sync::atomic::Ordering::Relaxed);
        assert!(
            !session.elab.kernel.machine.budget.cancel_requested(),
            "the flag is still watched"
        );
    })
}

/// L7: a check that panics doesn't leave the flag watched.
#[test]
fn a_panicking_check_stops_watching_the_cancel_flag() {
    with_stack(STACK, || {
        let mut session = session();
        let flag = session.cancel_flag();
        let mark = session.mark();
        let panicked = catch_unwind(AssertUnwindSafe(|| {
            let _ = session.cancellable_at(&mark, |_| -> () { panic!("an internal error") });
        }));
        assert!(panicked.is_err());
        flag.store(true, std::sync::atomic::Ordering::Relaxed);
        assert!(
            !session.elab.kernel.machine.budget.cancel_requested(),
            "the flag is still watched"
        );
    })
}

/// Where a file's syntax error lost the name `Short`, the editor leads a use of
/// it to that error, in the file, in its namespace and in others, and offers no
/// import of the library's `Std.Postgres.Cut.Short` (SW-8851).
#[test]
fn a_name_lost_to_a_syntax_error_is_not_looked_for_in_the_library() {
    let using = |namespace: &str, rest: &str, name: &str| {
        format!(
            "namespace {namespace}\n\nimport Std (Nat)\n{rest}\ndef use (s: {name}): Nat := 1\n"
        )
    };
    let files = [
        // `typ` for `type`: the parser finds no declaration here.
        (
            "src/Orders.sw",
            using(
                "Orders",
                "\ntyp Short where\n  | MkShort Nat\n\ndef one: Nat := 1\n",
                "Short",
            ),
        ),
        (
            "src/More.sw",
            using("Orders", "", "Short").replace("use", "more"),
        ),
        (
            "src/Wild.sw",
            using("Wild", "import Orders (..)\n", "Short"),
        ),
        (
            "src/Forgot.sw",
            using("Forgot", "import Orders (one)\n", "Short"),
        ),
        ("src/Dotted.sw", using("Dotted", "", "Orders.Short")),
    ];
    with_stack(STACK, || {
        let texts = (files.iter()).map(|(path, text)| (path.to_string(), text.clone()));
        let config = Some("sources: [src]\n".to_string());
        let mut live =
            LiveProject::new_loading_on_demand(session(), "lost", config, texts.collect());
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        let answers = live.answers();
        for (path, _) in &files {
            let place = stitchwort_driver::live::Place::Program(path.to_string());
            let found: Vec<_> = (answers[&place].diagnostics.iter())
                .filter(|d| d.code == "E-UNKNOWN-NAME")
                .collect();
            assert_eq!(found.len(), 1, "{path}: {found:?}");
            assert!(found[0].import.is_none(), "{path}: {found:?}");
            let shown = format!("{:?}", found[0]);
            assert!(!shown.contains("Postgres"), "{path}: {shown}");
            assert!(
                shown.contains("has a syntax error, and seems to declare `Short`"),
                "{path}: {shown}"
            );
        }
    })
}

/// However a declaration ends, it leaves nothing for the next: here a
/// theorem that is wholly `?`, one that is wrong, and one that waits for a
/// goal, where the search for a counterexample elaborates calls of the
/// statement after the declaration's own check (SW-9211). A leftover panics
/// at the next namespace's mark.
#[test]
fn a_statement_searched_for_a_counterexample_leaves_nothing_behind() {
    const COUNT: &str = "type Count = | Zero | Next (count: Count)

def count: Nat → Count
  | 0 => Zero
  | Succ n => Next (count n)

def held (n: Nat): Nat := ?
";
    with_stack(STACK, || {
        for theorem in [
            "theorem open (n: Nat): count n = count 2 := ?",
            "theorem wrong (n: Nat): count n = count 2 := byComputing",
            "theorem waits: count (held 1) = count 2 := byComputing",
        ] {
            let files = BTreeMap::from([
                (
                    "src/Alpha.sw".to_string(),
                    format!("namespace Alpha\n\n{COUNT}\n{theorem}\n"),
                ),
                ("src/Beta/Beta.sw".to_string(), BETA_FOO.to_string()),
            ]);
            let mut live = LiveProject::new(session(), "leaves", Some("{}".to_string()), files);
            let check = |live: &mut LiveProject| {
                let mut checked = Vec::new();
                while let Progress::Checked { .. } = live.step().expect("not cancelled") {
                    checked.push(live.last_checked().unwrap().to_string());
                }
                checked
            };
            assert_eq!(check(&mut live), ["Alpha", "Beta"], "{theorem}");
            live.set_text("src/Beta/Beta.sw", Some(BETA_BAR.to_string()));
            assert_eq!(check(&mut live), ["Beta"], "{theorem}");
        }
    })
}

/// A search leaves nothing for the next declaration either: a mark can be made
/// straight after its pattern is elaborated, and after a goal is opened for it
/// (SW-9215). Neither has an unknown, which would stay for the search to use,
/// and no mark can be made while there is one.
#[test]
fn what_a_search_elaborates_leaves_nothing_behind() {
    use stitchwort_elab::GoalSnapshot;
    const COUNT: &str = "type Count = | Zero | Next (count: Count)

def after (count: Count): Count := Next count

theorem same: after Zero = Next Zero := byComputing
";
    with_stack(STACK, || {
        let mut session = session();
        session.load("count.sw", COUNT).expect("checks");
        let call = (session.parse_expression("<search>", "after Zero")).expect("parses");
        let goal = (session.parse_expression("<goal>", "after Zero = Next Zero")).expect("parses");
        let kernel = &session.elab.kernel;
        let same = (kernel.env.defs().iter()).find(|d| &**d.path() == "Main.same");
        let snapshot = GoalSnapshot::target_for_tests(same.expect("declared").ty().clone());
        let span = goal.span();
        let mut left = Vec::new();
        for opened in ["search_pattern", "open_goal", "open_goal_at"] {
            // Whatever the one before left is gone.
            session.elab.infer_expr(&call).expect("checks");
            match opened {
                "search_pattern" => drop(session.elab.search_pattern(&call, &[]).expect("read")),
                "open_goal" => drop(session.elab.open_goal(&goal, 0).expect("opens")),
                _ => drop(session.elab.open_goal_at(&snapshot, span).expect("opens")),
            }
            match catch_unwind(AssertUnwindSafe(|| session.mark())) {
                Ok(mark) => session.release(mark),
                Err(_) => left.push(opened),
            }
        }
        assert_eq!(left, Vec::<&str>::new());
    })
}
