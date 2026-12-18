//! What the editor's live checks publish stays fresh, and a check that
//! panics leaves the session as it found it (SW-1922; the code review's
//! L5, L6 and L7).

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::live::{LiveFile, LiveProject, Progress};

const STACK: usize = 64 * 1024 * 1024;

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
