//! `stitchwort search`'s matching (SW-915, docs/proposals/search.md draft 3
//! §5.1, §8 S1a), on a small file: the three relations and their order, a
//! written `_` free to take structure (D2064), targets headed by one of a
//! theorem's variables (D2067), named holes under the pattern's binders,
//! and the patterns refused.

use stitchwort_core::{DataId, DefId};
use stitchwort_driver::driver::{Session, with_session};
use stitchwort_driver::search::{Options, Report, Scope, check_library_names};
use stitchwort_elab::LibraryIndex;
use stitchwort_elab::search::{Item, Mode, Opts, Side};
use stitchwort_syntax::{Diagnostic, SourceMap, Span};

const STACK: usize = 64 * 1024 * 1024;

/// `f` is opaque, so a call of it is only equal to a call with equal
/// arguments: the relations below can't be reached by computing it.
const SOURCE: &str = "\
opaque def f (x: Nat) (y: Nat): Nat := x

theorem fSelf (n: Nat): f n n = n unfolding f := byComputing

theorem fAny (a: Nat) (b: Nat): f a b = a unfolding f := byComputing

theorem fZero: f 0 0 = 0 unfolding f := byComputing

theorem fSucc (n: Nat): f (Succ n) 1 = Succ n unfolding f := byComputing

theorem pAt (p: Nat → Prop) (h: (n: Nat) → p n) (k: Nat): p k := h k

theorem anything (p: Prop) (h: p): p := h

theorem myTrans (x: Nat) (y: Nat) (z: Nat) (h1: x ≤ y) (h2: y ≤ z): x ≤ z := arithmetic

theorem notTrans (x: Nat) (y: Nat) (z: Nat) (h1: x ≤ y) (h2: x ≤ z): x ≤ z := h2
";

/// Searches the file for `query`: the report, or the error's code.
fn search(query: &str) -> Result<Report, String> {
    with_session(STACK, Session::for_stack, |session| {
        session.load("search.sw", SOURCE).expect("the file checks");
        session
            .search(query, &Options::default(), &Scope::File)
            .map_err(|d| d.code.to_string())
    })
}

/// Each result's name (without `Main.`), relation and place.
fn rows(report: &Report) -> Vec<(String, &'static str, &'static str)> {
    (report.results.iter())
        .map(|r| {
            let name = r.name.strip_prefix("Main.").unwrap_or(&r.name).to_string();
            (name, r.relation.unwrap(), r.place.unwrap())
        })
        .collect()
}

#[test]
fn matches_are_ranked_instance_then_generalisation_then_common_instance() {
    let report = search("f ?x ?x = _").unwrap();
    assert_eq!(report.search_tier, Some("filtered"));
    let rows = rows(&report);
    let named: Vec<(&str, &str)> = (rows.iter())
        .filter(|(n, _, _)| n.starts_with("f") && n != "f.unfold")
        .map(|(n, r, _)| (n.as_str(), *r))
        .collect();
    assert_eq!(
        named,
        [
            // Only the theorem's variables took structure; `fAny`'s two
            // were made one, so it is less specific than `fSelf`.
            ("fSelf", "instance"),
            ("fAny", "instance"),
            // Only `?x` did (`?x := 0`).
            ("fZero", "generalisation"),
            // Both: `?x := Succ n`, and `n := 0` to make `Succ n` be 1.
            ("fSucc", "commonInstance"),
        ],
        "{rows:?}"
    );
}

#[test]
fn a_written_hole_takes_structure_without_lowering_the_relation() {
    // `_` takes `0` and `Succ n` as it asks to: every match is an instance
    // (D2064), the closer fits first.
    let report = search("f _ _ = _").unwrap();
    let rows = rows(&report);
    assert!(rows.iter().all(|(_, r, _)| *r == "instance"), "{rows:?}");
    assert_eq!(rows[0].0, "fSelf", "{rows:?}");
}

#[test]
fn a_target_headed_by_a_theorem_variable_is_tried_but_a_bare_one_is_not() {
    // `p k` is tried (D2067); `anything`'s conclusion, a bare `p`, would
    // match everything and isn't.
    let report = search(r#"(?q: Nat → Prop) 3, "Main.""#).unwrap();
    let rows = rows(&report);
    assert_eq!(
        rows,
        [("pAt".to_string(), "instance", "conclusion")],
        "{rows:?}"
    );
}

#[test]
fn named_holes_mean_the_same_under_the_patterns_binders() {
    // `?b` is one unknown at both arrows, so the transitivity pattern finds
    // `myTrans` first, its parameters in the theorem's order or not.
    let report = search(r#"(?a: Nat) ≤ ?b → ?b ≤ ?c → ?a ≤ ?c, "Main.""#).unwrap();
    let rows = rows(&report);
    assert_eq!(rows[0].0, "myTrans", "{rows:?}");
    // `notTrans` fits only with its `x` and `y` made one: after.
    let at = |name: &str| rows.iter().position(|(n, _, _)| n == name);
    assert!(at("notTrans").is_none_or(|i| i > 0), "{rows:?}");
}

#[test]
fn a_pattern_that_is_a_hole_or_doesnt_elaborate_is_refused() {
    assert_eq!(search("_").err().as_deref(), Some("E-SEARCH-PATTERN"));
    assert_eq!(search("?x").err().as_deref(), Some("E-SEARCH-PATTERN"));
    assert_eq!(
        search("f _ _ = List.nope").err().as_deref(),
        Some("E-UNKNOWN-FIELD")
    );
    assert_eq!(search("f _, g _").err().as_deref(), Some("E-SEARCH-QUERY"));
}

/// A dot call on a hole is refused with the functions it might mean, also
/// where only elaborating the pattern shows that the name is a hole
/// (SW-8448).
#[test]
fn a_dot_call_on_a_hole_names_the_functions_it_might_mean() {
    for query in ["(?xs.filter ?p)", "(xs.filter p)", "(?xs.filter ?p) ++ ?xs"] {
        let error = with_session(STACK, Session::for_stack, |session| {
            (session.search(query, &Options::default(), &Scope::Project(Vec::new())))
                .expect_err("refused")
        });
        assert_eq!(error.code, "E-CANNOT-INFER", "{query}");
        assert!(
            error.notes[0].contains("`List.filter ?xs`"),
            "{query}: {error:?}"
        );
    }
}

/// A misspelt library name is refused by the library's index alone, with the
/// error the loaded library gives (SW-8533).
#[test]
fn a_misspelt_library_name_is_refused_as_the_loaded_library_does() {
    for query in [
        "List.filterr ?p ?xs = _",
        "Nat → Std.List.lenght _ = 0",
        "List.filterr",
    ] {
        let early = check_library_names(query, STACK, &mut SourceMap::new()).expect_err("early");
        let late = with_session(STACK, Session::for_stack, |session| {
            (session.search(query, &Options::default(), &Scope::Project(Vec::new())))
                .expect_err("late")
        });
        let said = |d: &Diagnostic| {
            let labels: Vec<_> = (d.labels.iter())
                .map(|l| (l.span.range(), l.message.clone()))
                .collect();
            (d.message.clone(), labels, d.notes.clone())
        };
        assert_eq!(said(&early), said(&late), "{query}");
    }
}

/// No name the checked library has is refused by its index, those the
/// compiler generates (constructors, fields, derived functions) included.
#[test]
fn no_name_of_the_library_is_taken_for_a_misspelling() {
    let names = with_session(STACK, Session::for_stack, |session| {
        crate::search_bench::load_library(session);
        let g = session.elab.ev();
        let mut names: Vec<String> = Vec::new();
        for d in 0..g.env.defs().len() {
            names.push(g.def(DefId(d)).path().to_string());
        }
        for d in 0..g.env.datas().len() {
            let data = g.data(DataId(d));
            names.push(data.path().to_string());
            for ctor in data.ctors() {
                names.push(format!("{}.{}", data.path(), ctor.name));
            }
        }
        names
    });
    let index = LibraryIndex::standard(STACK).expect("the index");
    let at = Span::new(SourceMap::new().add("<name>", ""), 0, 0);
    let refused: Vec<&String> = (names.iter())
        // One with a `%` can't be written.
        .filter(|name| !name.contains('%') && index.misspelt(name, at).is_some())
        .collect();
    assert!(names.len() > 10_000, "{}", names.len());
    assert_eq!(refused, Vec::<&String>::new());
    // A dot call on a constructor, a longer name, and another language's.
    for name in [
        "Less.flippedd",
        "List.filter.eqq",
        "Nat.times",
        "Nat.ofIntt",
    ] {
        assert!(index.misspelt(name, at).is_none(), "{name}");
    }
}

#[test]
fn rewrite_mode_takes_either_side_of_an_equation() {
    let options = Options {
        rewrite: true,
        ..Options::default()
    };
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("search.sw", SOURCE).expect("the file checks");
        session
            .search("f (Succ _) _", &options, &Scope::File)
            .unwrap()
    });
    let rows = rows(&report);
    assert_eq!(
        rows[0],
        ("fSucc".to_string(), "instance", "left"),
        "{rows:?}"
    );
    assert_eq!(report.results[0].equation, Some("eq"));
}

#[test]
fn the_relaxed_pass_lists_only_related_candidates() {
    // Nothing names both `f` and `Nat.min`: the relaxed pass runs. For a
    // pattern with premises it lists neither `pAt` (its `p k` takes any
    // pattern whole) nor anything that names neither (SW-935).
    let report = search(r#"(n: Nat) → f n n = n → Nat.min n n = n, "Main.""#).unwrap();
    assert_eq!(report.search_tier, Some("relaxed"), "{report:?}");
    let rows = rows(&report);
    assert!(
        !rows.iter().any(|(n, _, _)| n == "pAt" || n == "anything"),
        "{rows:?}"
    );
}

#[test]
fn the_relaxed_pass_doesnt_relate_a_thunk_pattern_through_unit() {
    // `() → Bool` names `()` and `Bool`; `thunk`'s premise `() → a` shares
    // only the `()`, which says nothing (SW-4941).
    let source = "theorem thunk [a: Type] (p: () → a) (k: a): p () = k → k = k := ?\n";
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("thunk.sw", source).expect("the file checks");
        session
            .search("() → Bool", &Options::default(), &Scope::File)
            .unwrap()
    });
    let mine: Vec<&str> = (report.results.iter())
        .map(|r| r.name.as_str())
        .filter(|n| n.starts_with("Main."))
        .collect();
    assert!(mine.is_empty(), "{mine:?}");
}

#[test]
fn the_filtered_pass_doesnt_match_a_premise_through_a_variable_taking_unit() {
    // `q: k → Bool` meets `() → Bool` only by `k := ()` (the `()` in the
    // type lets it through the filter); `thunkBool`'s `p: () → Bool` is the
    // real match (SW-4973).
    let source = "\
theorem viaVariable [k: Type] (q: k → Bool) (xs: List (k, ())): xs.all (e => q e.fst) = xs.all (e => q e.fst) := ?
theorem thunkBool (p: () → Bool): p () = p () := ?
";
    let report = with_session(STACK, Session::for_stack, |session| {
        let _ = session.load("unit.sw", source);
        session
            .search("() → Bool", &Options::default(), &Scope::File)
            .unwrap()
    });
    let mine: Vec<&str> = (report.results.iter())
        .map(|r| r.name.as_str())
        .filter(|n| n.starts_with("Main."))
        .collect();
    assert_eq!(mine, ["Main.thunkBool"], "{:?}", report.search_tier);
}

#[test]
fn the_open_abilities_tier_doesnt_match_a_premise_through_a_generic_result() {
    // Nothing pure is `() → Bool`, so the search runs again with abilities
    // left open. `viaParser`'s `p: () → {Parse t} a` meets it only by
    // `a := Bool`; `thunkBool`'s premise is the real match (SW-4977).
    let source = "\
import Std (Parse)

theorem viaParser [t a: Type] (p: () → {Parse t} a) (x: Bool): p = p := ?
theorem thunkBool (p: () → {Parse Char} Bool): p = p := ?
";
    let report = with_session(STACK, Session::for_stack, |session| {
        let _ = session.load("unit.sw", source);
        session
            .search("() → Bool", &Options::default(), &Scope::File)
            .unwrap()
    });
    let mine: Vec<&str> = (report.results.iter())
        .map(|r| r.name.as_str())
        .filter(|n| n.starts_with("Main."))
        .collect();
    assert_eq!(mine, ["Main.thunkBool"], "{:?}", report.search_tier);
}

#[test]
fn the_relaxed_pass_doesnt_match_a_premise_through_a_variable_taking_the_rest() {
    // Nothing names both `Gadget` and `Nat`, so the relaxed pass runs.
    // `viaPremise`'s `q: Nat → a` meets `Nat → Nat → Gadget` only by
    // `a := Nat → Gadget` (SW-4977).
    let source = "\
type Gadget =
  | Mk (n: Nat)

theorem viaPremise [a: Type] (q: Nat → a) (w: Nat): q w = q w := ?
";
    let report = with_session(STACK, Session::for_stack, |session| {
        let _ = session.load("gadget.sw", source);
        session
            .search("Nat → Nat → Gadget", &Options::default(), &Scope::File)
            .unwrap()
    });
    let mine: Vec<&str> = (report.results.iter())
        .map(|r| r.name.as_str())
        .filter(|n| n.starts_with("Main."))
        .collect();
    assert_eq!(report.search_tier, Some("relaxed"));
    assert!(mine.is_empty(), "{mine:?}");
}

/// Searches the library for `query`: the report, and its results' names.
fn library_search(query: &str) -> (Report, Vec<String>) {
    let options = Options {
        limit: 50,
        ..Options::default()
    };
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("search.sw", SOURCE).expect("the file checks");
        session
            .search(query, &options, &Scope::File)
            .unwrap_or_else(|d| panic!("{query}: {} {}", d.code, d.message))
    });
    let names = report.results.iter().map(|r| r.name.clone()).collect();
    (report, names)
}

#[test]
fn an_equality_test_finds_the_lemmas_about_the_types_own_equality() {
    // `n == n` on `Nat` is `(Nat.decEq n n).holds`, which is `Nat.equal n n`,
    // the form std's lemmas about `Nat` are stated in (SW-2186).
    let (report, names) = library_search("((?n: Nat) == ?n) = True");
    assert_eq!(report.search_tier, Some("filtered"));
    assert!(names.contains(&"Std.Nat.equalRefl".into()), "{names:?}");
    let (_, names) = library_search("((?m: Nat) == ?n) = True → ?m = ?n");
    assert!(names.contains(&"Std.Nat.equalSound".into()), "{names:?}");
}

#[test]
fn an_iff_premise_also_matches_its_two_directions_as_premises() {
    // `Bool.eqOf` takes `a = True → b = True` and the converse, not the `↔`
    // (SW-2186); `Bool.eqOfIff`, which takes the `↔`, is found too.
    let (_, names) = library_search("((?one: Bool) = True ↔ ?other = True) → ?one = ?other");
    assert!(names.contains(&"Std.Bool.eqOf".into()), "{names:?}");
    assert!(names.contains(&"Std.Bool.eqOfIff".into()), "{names:?}");
}

#[test]
fn a_conjunction_nothing_states_is_searched_a_side_at_a_time() {
    // std has `Nat.leMaxLeft` and `Nat.leMaxRight`, not their conjunction
    // (SW-2186).
    let (report, names) =
        library_search("(?m: Nat) → (?n: Nat) → (?m ≤ Nat.max ?m ?n ∧ ?n ≤ Nat.max ?m ?n)");
    assert_eq!(report.search_tier, Some("filtered"));
    assert_eq!(
        names[..2],
        ["Std.Nat.leMaxLeft", "Std.Nat.leMaxRight"],
        "{names:?}"
    );
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.contains("each side of a conjunction")),
        "{:?}",
        report.warnings
    );
}

#[test]
fn an_equation_is_also_searched_the_other_way_round() {
    // Nothing states `n = f n n`; `fSelf` states it the other way round
    // (SW-2186).
    let report = search(r#"?x = f ?x ?x, "Main.""#).unwrap();
    assert_eq!(report.search_tier, Some("filtered"));
    let rows = rows(&report);
    assert_eq!(
        rows.first(),
        Some(&("fSelf".to_string(), "instance", "conclusion")),
        "{rows:?}"
    );
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.contains("the other way round")),
        "{:?}",
        report.warnings
    );
}

#[test]
fn the_conclusion_says_what_a_hole_in_a_premise_is() {
    // `?k ∉ ?m` is read before `Map.get ?m ?k` says that `?m` is a map, and
    // takes it for a list (SW-9457).
    let (report, names) = library_search_with_maps("?k ∉ ?m → Map.get ?m ?k = None");
    assert_eq!(report.search_tier, Some("filtered"));
    assert_eq!(names[0], "Std.Map.getNoneOfNotMem", "{names:?}");
    // One that is wrong either way has the error of the first reading.
    let error = search("?x = 1 → f ?x = ?x → True = f ?x").unwrap_err();
    assert_eq!(error, "E-TYPE-MISMATCH");
}

#[test]
fn a_test_that_is_false_is_also_searched_as_one_that_is_not_true() {
    // `k ∉ m` is `¬(m.contains k = True)`, how std's lemmas say it (SW-9457).
    let (report, names) =
        library_search_with_maps("Map.contains ?m ?k = False → Map.get ?m ?k = None");
    assert_eq!(report.search_tier, Some("filtered"));
    assert!(
        names.contains(&"Std.Map.getNoneOfNotMem".into()),
        "{names:?}"
    );
}

#[test]
fn a_type_variable_is_not_matched_with_a_proposition() {
    // `List.find`'s own lemmas take a `p: a → Bool`, which isn't `_ = None → _`
    // for any type `a` (SW-9457).
    let (_, names) = library_search_with_maps("List.find ?xs ?p = None → _");
    let at = |name: &str| names.iter().position(|n| n == name);
    let found = at("Std.List.findNoneFails").unwrap_or_else(|| panic!("{names:?}"));
    let after = at("Std.List.find.eq2").or(at("Std.List.find.eq2.ifTrue"));
    assert!(after.is_none_or(|after| found < after), "{names:?}");
    // One whose premise it is, after a parameter of a type it could take.
    assert!(
        names.contains(&"Std.List.findNoneNotMem".into()),
        "{names:?}"
    );
}

/// A search of the library with the files that `loading` uses loaded as well.
fn library_search_loading(loading: &str, query: &str) -> (Report, Vec<String>) {
    let source = format!("{loading}\n{SOURCE}");
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("search.sw", &source).expect("the file checks");
        session
            .search(query, &Options::default(), &Scope::File)
            .unwrap_or_else(|d| panic!("{query}: {} {}", d.code, d.message))
    });
    let names = report.results.iter().map(|r| r.name.clone()).collect();
    (report, names)
}

/// A search of the library with `Std.DecEq.refl`'s file loaded as well.
fn library_search_with_decidable(query: &str) -> (Report, Vec<String>) {
    library_search_loading(
        "theorem loadsDecidable (n: Nat): n = n := Std.DecEq.sound (Std.DecEq.refl n)",
        query,
    )
}

/// A search of the library with the lemmas about `Map.get` and `List.find`
/// loaded as well.
fn library_search_with_maps(query: &str) -> (Report, Vec<String>) {
    library_search_loading(
        "import Std (List, Map, Nat)\n\
         theorem loadsMap (m: Map Nat Nat) (k: Nat) (no: k ∉ m): m.get k = None := m.getNoneOfNotMem k no\n\
         theorem loadsFind (xs: List Nat) (p: Nat → Bool) (none: xs.find p = None) (x: Nat) \
         (member: x ∈ xs): p x = False := List.findNoneFails xs p none x member",
        query,
    )
}

#[test]
fn an_equation_premise_on_a_hole_is_searched_with_the_hole_replaced() {
    // `x = y → (x == y) = True` is proved by `DecEq.refl` once `y` is `x`
    // (SW-7198; SW-2182's `eqTrue` and `equalOf`).
    for query in [
        "(?x: Nat) = ?y → ((?x) == ?y) = True",
        "(?a: Nat) = ?b → ((?a) == ?b) = True",
    ] {
        let (report, names) = library_search_with_decidable(query);
        assert_eq!(report.search_tier, Some("filtered"), "{query}");
        assert!(
            names.contains(&"Std.DecEq.refl".into()),
            "{query}: {names:?}"
        );
        assert!(
            report
                .warnings
                .iter()
                .any(|w| w.contains("equation premise")),
            "{:?}",
            report.warnings
        );
    }
}

#[test]
fn an_equation_premise_finds_the_lemma_about_one_value_twice() {
    // `Nat.absDiffSelf` states `absDiff m m = 0`; the pattern has `a = b`
    // as a premise (SW-7198; SW-2182's `absDiffFixed`).
    let (_, names) = library_search("(?a: Nat) = ?b → ?a.absDiff ?b = 0");
    assert!(names.contains(&"Std.Nat.absDiffSelf".into()), "{names:?}");
}

#[test]
fn an_equation_premise_on_a_call_is_not_substituted() {
    // Both sides are calls, not holes: nothing is substituted, so no
    // alternative is searched.
    let report = search("f ?a ?b = f ?b ?a → f ?a ?b = ?a").unwrap();
    assert!(
        !report
            .warnings
            .iter()
            .any(|w| w.contains("equation premise")),
        "{:?}",
        report.warnings
    );
}

/// Overloaded operators with operands nothing types (SW-927).
const OVERLOADED: &str = "\
theorem textJoin (a: Text) (b: Text): a ++ b = b ++ a := ?
theorem listJoin (xs: List Nat) (ys: List Nat): xs ++ ys = ys ++ xs := ?
theorem natPlus (n: Nat): n + 0 = n := arithmetic
theorem intPlus (n: Int): n + 0 = n := arithmetic
";

fn overloaded(query: &str) -> Report {
    with_session(STACK, Session::for_stack, |session| {
        // The `?`s make the file fail to load; what checked stays, and the
        // unfinished theorems aren't searched, but their types are what
        // the patterns below need to elaborate against.
        let _ = session.load("overloaded.sw", OVERLOADED);
        session
            .search(query, &Options::default(), &Scope::File)
            .unwrap_or_else(|d| panic!("{query}: {} {}", d.code, d.message))
    })
}

fn names(report: &Report) -> Vec<String> {
    (report.results.iter())
        .filter_map(|r| r.name.strip_prefix("Main.").map(str::to_string))
        .collect()
}

#[test]
fn an_append_of_holes_is_tried_as_lists_texts_and_bytes() {
    // Nothing in `_ ++ _ = _` says lists, texts or bytes: the three readings
    // are searched and merged.
    let report = overloaded("_ ++ _ = _");
    assert_eq!(
        report.query.resolutions,
        [
            "List.append _ _ = _",
            "Text.append _ _ = _",
            "Bytes.append _ _ = _"
        ],
        "{:?}",
        report.query
    );
    // `List.length` says lists: the text reading doesn't elaborate, and the
    // pattern as written, whose `++` waits until `List.length` says lists
    // (stage 7), is the same as the list reading, so it is the only one.
    let report = overloaded("List.length (_ ++ _) = _");
    assert!(report.query.resolutions.is_empty(), "{:?}", report.query);
    assert_eq!(
        report.query.elaborated.as_deref(),
        Some("(_ ++ _).length = _")
    );
}

#[test]
fn an_append_of_holes_before_a_dot_is_tried_as_each_type() {
    // All three types have a `length`.
    let report = overloaded("(_ ++ _).length = _");
    assert_eq!(report.query.resolutions.len(), 3, "{:?}", report.query);
    // Only a list has a `sum`: one reading elaborates.
    let report = overloaded("(_ ++ _).sum = _");
    assert_eq!(
        report.query.elaborated.as_deref(),
        Some("(_ ++ _).sum = _"),
        "{:?}",
        report.query
    );
}

#[test]
fn arithmetic_on_holes_is_tried_at_nat_and_at_int() {
    let report = overloaded(r#"_ + 0 = _, "Main.""#);
    let found = names(&report);
    assert!(found.contains(&"natPlus".to_string()), "{found:?}");
    assert!(found.contains(&"intPlus".to_string()), "{found:?}");
    // A leaf with a type decides the group: one reading.
    let report = overloaded("List.length _ + _ = _");
    assert!(report.query.resolutions.is_empty(), "{:?}", report.query);
}

/// `--in` (SW-993): only declarations in the namespaces given, the
/// namespace written in full; one that names nothing says so.
#[test]
fn in_limits_the_search_to_a_namespace() {
    let search = |query: &str, namespaces: &[&str]| {
        with_session(STACK, Session::for_stack, |session| {
            session.load("search.sw", SOURCE).expect("the file checks");
            let options = Options {
                within: namespaces.iter().map(|n| n.to_string()).collect(),
                limit: usize::MAX,
                ..Options::default()
            };
            (session.search(query, &options, &Scope::File)).expect("searched")
        })
    };
    let within = |namespaces: &[&str]| search("_ ≤ _", namespaces);
    let report = within(&["Std.Nat"]);
    let found: Vec<&str> = report.results.iter().map(|r| r.name.as_str()).collect();
    assert!(!found.is_empty());
    assert!(found.iter().all(|n| n.starts_with("Std.Nat.")), "{found:?}");
    let report = within(&["Main"]);
    let found: Vec<&str> = report.results.iter().map(|r| r.name.as_str()).collect();
    assert!(found.contains(&"Main.myTrans"), "{found:?}");
    assert!(found.iter().all(|n| n.starts_with("Main.")), "{found:?}");
    let report = within(&["Std.Na"]);
    assert!(report.results.is_empty());
    assert!(
        (report.warnings.iter()).any(|w| w.contains("no declaration is in Std.Na")),
        "{:?}",
        report.warnings
    );
    // The library's namespaces by their short names too, as they are imported.
    let report = within(&["Nat"]);
    let found: Vec<&str> = report.results.iter().map(|r| r.name.as_str()).collect();
    assert!(!found.is_empty());
    assert!(found.iter().all(|n| n.starts_with("Std.Nat.")), "{found:?}");
    // One that has declarations, none of which fits, isn't said to be empty.
    let report = search("\"noSuchName\"", &["Std.Nat"]);
    assert!(report.results.is_empty());
    assert!(report.warnings.is_empty(), "{:?}", report.warnings);
}

/// A pattern may begin with an `[auto]` binder (SW-2553): it matches a
/// lemma's instance argument instead of stopping the match, and finds what
/// the same pattern without the binder does. A search sees only the library
/// files the session loaded (`stitchwort search` loads them all), so the
/// file uses `DecEq.refl` to load its file, `std/Decidable` (SW-6056).
#[test]
fn a_pattern_starting_with_an_auto_binder_finds_the_instance_lemma() {
    let source = format!(
        "{SOURCE}\ntheorem loadsDecidable (n: Nat): n = n := Std.DecEq.sound (Std.DecEq.refl n)\n"
    );
    let found = |query: &str| {
        with_session(STACK, Session::for_stack, |session| {
            session.load("search.sw", &source).expect("the file checks");
            let report = session
                .search(query, &Options::default(), &Scope::File)
                .unwrap_or_else(|d| panic!("{query}: {} {}", d.code, d.message));
            (
                report.search_tier,
                report.results.first().map(|r| r.name.clone()),
            )
        })
    };
    let (tier, first) = found("[auto eq: DecEq ?a] → (x: ?a) → (x == x) = True");
    assert_eq!(tier, Some("filtered"));
    assert_eq!(first.as_deref(), Some("Std.DecEq.refl"));
    // The pattern without the binder still finds it first.
    let (_, plain) = found("(?x == ?x) = True");
    assert_eq!(plain.as_deref(), Some("Std.DecEq.refl"));
}

#[test]
fn the_library_namespace_import_line_imports_cleanly() {
    with_session(STACK, Session::for_stack, |session| {
        session.load("search.sw", SOURCE).expect("the file checks");
        let diagnostics = session.import_library_namespaces();
        assert!(
            diagnostics.is_empty(),
            "the library import line failed: {diagnostics:?}"
        );
    });
}

/// A file may define a name the library also has (`Pair`): the library's
/// import line skips that namespace, so the search still runs and finds the
/// library's theorems (SW-4901, SW-4904).
#[test]
fn a_file_defining_its_own_pair_still_searches_the_library() {
    const PAIR: &str = "\
type Pair = | MkPair (n: Nat)

def pairN (p: Pair): Nat := match p with
  | MkPair n => n
";
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("pair.sw", PAIR).expect("the file checks");
        session
            .search("List.length (_ ++ _)", &Options::default(), &Scope::File)
            .unwrap_or_else(|d| panic!("{}: {}", d.code, d.message))
    });
    let from_std: Vec<&str> = (report.results.iter())
        .map(|r| r.name.as_str())
        .filter(|n| n.starts_with("Std."))
        .collect();
    assert!(!from_std.is_empty(), "{from_std:?}");
}

/// The same for a file defining its own `List`: the library's `List`
/// namespace clashes, so its import is skipped, but a text query still finds
/// the library's declarations (SW-4901, SW-4904).
#[test]
fn a_file_defining_its_own_list_still_searches_the_library() {
    const LIST: &str = "\
type List = | MkList (n: Nat)

def listN (xs: List): Nat := match xs with
  | MkList n => n
";
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("list.sw", LIST).expect("the file checks");
        let options = Options {
            limit: usize::MAX,
            ..Options::default()
        };
        session
            .search("\"length\"", &options, &Scope::File)
            .unwrap_or_else(|d| panic!("{}: {}", d.code, d.message))
    });
    let from_std: Vec<&str> = (report.results.iter())
        .map(|r| r.name.as_str())
        .filter(|n| n.starts_with("Std."))
        .collect();
    assert!(
        from_std.iter().any(|n| n.starts_with("Std.List.")),
        "{from_std:?}"
    );
}

/// A namespace that defines its own `Pair` and `length`, both also names
/// in the library, for patterns naming them (SW-4951). `length` is opaque,
/// so a call of it doesn't compute away.
const PROBE: &str = "\
namespace Probe

type Pair = | MkPair (n: Nat)

def pairN (p: Pair): Nat := match p with
  | MkPair n => n

opaque def length (n: Nat): Nat := n
";

/// A session whose library is the core, which has `Pair` and
/// `List.length`, and one small file: a search loads the whole library, and
/// checking the real one takes minutes.
fn session_with_small_library(stack: usize) -> Session {
    const LIBRARY: &str =
        "def Pair.total (pair: Pair Nat Nat): Nat := match pair with\n  | (x, y) => x + y\n";
    let mut session = Session::with_library_files(&[("Pair.sw", LIBRARY)], false, false)
        .expect("the small library loads");
    session.elab.options.limits = stitchwort_core::Limits::for_stack(stack);
    session
}

/// Searches for `query` in a project of `PROBE` and a file of another
/// namespace that imports it, the results' names: as `stitchwort search`
/// does in the project, or as the editor's search does from that file.
fn probe_search(query: &str, from_a_file: bool) -> Result<Vec<String>, String> {
    use stitchwort_driver::project::{MemoryFiles, Target};
    const USER: &str = "namespace User\n\nimport Probe (..)\n\ndef one (p: Pair): Nat := pairN p\n";
    let files = MemoryFiles {
        files: [
            ("stitchwort.yaml", "sources: [src]\n"),
            ("src/probe.sw", PROBE),
            ("src/user.sw", USER),
        ]
        .into_iter()
        .map(|(p, t)| (p.to_string(), t.to_string()))
        .collect(),
        reversed: false,
    };
    let options = Options {
        limit: usize::MAX,
        ..Options::default()
    };
    with_session(STACK, session_with_small_library, |session| {
        let report = if from_a_file {
            session
                .search_in_project("proj", &files, "src/user.sw", None, query, &options)
                .expect("not cancelled")
        } else {
            session
                .load_project(&files, "proj", &Target::Everything)
                .expect("the project checks");
            session.elab.leave_namespace();
            (session.elab.load_all_libraries()).expect("the small library checks");
            let scope = Scope::Project(vec!["Probe".to_string(), "User".to_string()]);
            session.search(query, &options, &scope)
        };
        report
            .map(|r| r.results.into_iter().map(|r| r.name).collect())
            .map_err(|d| format!("{}: {}", d.code, d.message))
    })
}

/// A pattern names what the same text names in the project's code: the
/// project's `Pair`, which hides the library's there, not the library's
/// (SW-4951: `E-ARITY`, from `Std.Pair`'s two parameters).
#[test]
fn a_pattern_naming_a_projects_own_pair_finds_its_functions() {
    for from_a_file in [true, false] {
        let names = probe_search("Pair → Nat", from_a_file).unwrap();
        assert!(names.iter().any(|n| n == "Probe.pairN"), "{names:?}");
    }
    // The library's is still reached in full.
    let names = probe_search("Std.Pair Nat Nat → Nat", false).unwrap();
    assert!(names.iter().any(|n| n == "Std.Pair.total"), "{names:?}");
}

/// The same for a lowercase name: the project's `length`, not a hole
/// (so before SW-4951 too).
#[test]
fn a_pattern_naming_a_projects_own_length_finds_it() {
    for from_a_file in [false, true] {
        let names = probe_search("length _", from_a_file).unwrap();
        assert_eq!(names, ["Probe.length.unfold"]);
    }
}

/// A search from a file (the editor's `stitchwort/search`) stops part way
/// once its cancel flag is set, rather than running to its end: a query
/// typed over in the editor costs little more than what it had compared
/// (SW-4942). `_ = _` names nothing, so every theorem is compared: far
/// longer than the moment before the flag is set.
#[test]
fn a_search_from_a_file_stops_when_cancelled_part_way() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    with_session(STACK, Session::eager_for_stack, |session| {
        let flag = Arc::new(AtomicBool::new(false));
        session.share_cancel_flag(flag.clone());
        let setter = {
            let flag = flag.clone();
            std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(100));
                flag.store(true, Ordering::Relaxed);
            })
        };
        let found = session.search_in_text("search.sw", SOURCE, "_ = _", &Options::default());
        setter.join().unwrap();
        assert!(
            found.is_err(),
            "not cancelled: {:?}",
            found.map(|r| r.map(|r| r.total))
        );
    })
}

/// Rows with abilities left open (D3765,
/// docs/proposals/search-open-abilities.md).
const ROWS: &str = "\
type Doc = | MkDoc

ability Tick where
  tick: () -> {Tick} Nat

ability Note where
  note: Text -> {Note} ()

def pureCount (d: Doc): Nat := 0

def tickCount (d: Doc): {Tick} Nat := tick()

def bothCount (d: Doc): {Note, Tick} Nat :=
  note \"n\"
  tick()

def loopCount (d: Doc): {Partial} Nat := loopCount d

def tickFlag (d: Doc): {Tick} Bool := tick() == 0

def oneTick: {Tick} Nat := tick()
";

fn rows_search(query: &str) -> Result<Report, (String, Vec<String>)> {
    with_session(STACK, Session::for_stack, |session| {
        session.load("rows.sw", ROWS).expect("the file checks");
        session
            .search(query, &Options::default(), &Scope::File)
            .map_err(|d| (d.code.to_string(), d.notes.clone()))
    })
}

/// Each result in the file's namespace, with the abilities it took; not
/// the helpers a partial definition generates (`loopCount.recur`).
fn taken(report: &Report) -> Vec<(String, usize)> {
    (report.results.iter())
        .filter_map(|r| Some((r.name.strip_prefix("Main.")?.to_string(), r.abilities_taken)))
        .filter(|(name, _)| !name.contains('.'))
        .collect()
}

#[test]
fn an_open_row_matches_any_abilities_fewest_first() {
    // `{_}` takes the empty row, abilities in any number, and `Partial`.
    let report = rows_search("Doc → {_} Nat").unwrap();
    assert_eq!(report.search_tier, Some("filtered"), "{report:?}");
    let found = taken(&report);
    assert_eq!(
        found,
        [
            ("pureCount".to_string(), 0),
            ("loopCount".to_string(), 1),
            ("tickCount".to_string(), 1),
            ("bothCount".to_string(), 2),
        ],
        "{found:?}"
    );
}

#[test]
fn a_row_with_a_tail_hole_needs_the_abilities_written() {
    // `{Tick | _}`: `Tick` and maybe more, the closest first.
    let found = taken(&rows_search("Doc → {Tick | _} Nat").unwrap());
    assert_eq!(
        found,
        [("tickCount".to_string(), 0), ("bothCount".to_string(), 1)],
        "{found:?}"
    );
    // Written in either order, the row is a set.
    let found = taken(&rows_search("Doc → {Tick, Note | _} Nat").unwrap());
    assert_eq!(found, [("bothCount".to_string(), 0)], "{found:?}");
    // A closed row is exact.
    let found = taken(&rows_search("Doc → {Tick} Nat").unwrap());
    assert_eq!(found, [("tickCount".to_string(), 0)], "{found:?}");
}

#[test]
fn a_named_row_that_took_abilities_is_a_generalisation() {
    let report = rows_search("Doc → {?e} Nat").unwrap();
    let relation = |name: &str| {
        (report.results.iter())
            .find(|r| r.name == format!("Main.{name}"))
            .and_then(|r| r.relation)
    };
    assert_eq!(relation("pureCount"), Some("instance"), "{report:?}");
    assert_eq!(relation("tickCount"), Some("generalisation"), "{report:?}");
}

#[test]
fn a_pure_pattern_that_finds_nothing_leaves_the_abilities_open() {
    // `Doc → Nat` is pure, as the type is.
    let report = rows_search("Doc → Nat").unwrap();
    assert_eq!(report.search_tier, Some("filtered"));
    assert_eq!(taken(&report), [("pureCount".to_string(), 0)]);
    // Nothing pure is a `Doc → Bool`: searched again as `Doc → {_} Bool`.
    let report = rows_search("Doc → Bool").unwrap();
    assert_eq!(report.search_tier, Some("openAbilities"), "{report:?}");
    assert_eq!(taken(&report), [("tickFlag".to_string(), 1)]);
    assert!(
        (report.warnings.iter()).any(|w| w.contains("`Doc → {_} Bool`")),
        "{:?}",
        report.warnings
    );
}

#[test]
fn a_pure_pattern_doesnt_match_through_a_hole_taking_abilities() {
    // `Doc → ?r` is pure, so `?r` doesn't take `{Tick} Nat` or
    // `{Partial} Nat`. A row variable of the candidate may still be the
    // empty row (`applyDoc`), and a hole may become an effectful arrow
    // (`curried`), as a type variable may in code (SW-6457).
    let source = "\
type Doc = | MkDoc

ability Tick where
  tick: () -> {Tick} Nat

def pureCount (d: Doc): Nat := 0

def tickCount (d: Doc): {Tick} Nat := tick()

def loopCount (d: Doc): {Partial} Nat := loopCount d

def applyDoc (d: Doc) (k: Doc -> {e} Nat): {e} Nat := k d

def curried (d: Doc): Nat -> {Tick} Nat := n => tick()
";
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("pure.sw", source).expect("the file checks");
        let options = Options {
            limit: usize::MAX,
            ..Options::default()
        };
        session.search("Doc → ?r", &options, &Scope::File).unwrap()
    });
    assert_eq!(report.search_tier, Some("filtered"), "{report:?}");
    let mut mine: Vec<&str> = (report.results.iter())
        .filter_map(|r| r.name.strip_prefix("Main."))
        .filter(|n| !n.contains('.'))
        .collect();
    mine.sort();
    assert_eq!(mine, ["applyDoc", "curried", "pureCount"], "{report:?}");
}

#[test]
fn a_conclusion_made_of_the_candidates_own_variables_ranks_after_real_matches() {
    // `run`'s conclusion `{e} a` is its own variables, so it is an instance
    // match for any `Doc → ?r`; `pureCount` is a real one, where `?r` took
    // `Nat`. The real one comes first (D3765, SW-6474).
    let source = "\
type Doc = | MkDoc

def pureCount (d: Doc): Nat := 0

def run (d: Doc) (k: Doc -> {e} a): {e} a := k d
";
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("absorb.sw", source).expect("the file checks");
        let options = Options {
            limit: usize::MAX,
            ..Options::default()
        };
        session.search("Doc → ?r", &options, &Scope::File).unwrap()
    });
    let mine: Vec<&str> = (report.results.iter())
        .filter_map(|r| r.name.strip_prefix("Main."))
        .filter(|n| !n.contains('.'))
        .collect();
    assert_eq!(mine, ["pureCount", "run"], "{report:?}");
}

#[test]
fn a_candidate_whose_row_is_a_comp_itself_is_pure_only_with_no_operations() {
    // A `Comp op res a` written by hand reaches search as `Comp`, not as
    // `CompIn` or `CompD`. Its first argument is its operations
    // (`Effect.Comp`'s definition, std/core/Effect.sw), so `NoOp` is pure
    // and any other operations make `Doc → ?r` perform (SW-6475).
    let source = "\
import Std.Effect (Comp, NoOp, NoRes)

type Doc = | MkDoc

type Op = | MkOp

def rawPure (d: Doc): Comp NoOp NoRes Nat := 0

def rawOp [c: Comp Op (o => Nat) Nat] (d: Doc): Comp Op (o => Nat) Nat := c
";
    let report = with_session(STACK, Session::for_stack, |session| {
        session.load("comp.sw", source).expect("the file checks");
        let options = Options {
            limit: usize::MAX,
            ..Options::default()
        };
        session.search("Doc → ?r", &options, &Scope::File).unwrap()
    });
    assert_eq!(report.search_tier, Some("filtered"), "{report:?}");
    let mut mine: Vec<&str> = (report.results.iter())
        .filter_map(|r| r.name.strip_prefix("Main."))
        .filter(|n| !n.contains('.'))
        .collect();
    mine.sort();
    assert_eq!(mine, ["rawPure"], "{report:?}");
}

#[test]
fn a_pattern_starting_with_a_row_is_a_computation_type_not_a_record() {
    // A leading `{…}` was read as a record update and failed with E-PARSE
    // (SW-4958).
    // Results ending in the type match too, as a pattern's tail does.
    for (pattern, abilities) in [("{Tick} Nat", 0), ("{Tick | _} Nat", 0)] {
        let found = taken(&rows_search(pattern).unwrap());
        assert!(
            found.contains(&("oneTick".to_string(), abilities)),
            "{pattern}: {found:?}"
        );
    }
    // The other spelling is still refused with its pointer.
    let (code, _) = rows_search("{Tick, _} Nat").unwrap_err();
    assert_eq!(code, "E-SEARCH-PATTERN");
}

#[test]
fn row_holes_written_another_way_are_refused_with_a_pointer() {
    let (code, notes) = rows_search("Doc → {Tick, _} Nat").unwrap_err();
    assert_eq!(code, "E-SEARCH-PATTERN");
    assert!(
        notes.iter().any(|n| n.contains("{Parse _ | _}")),
        "{notes:?}"
    );
    let (code, notes) = rows_search("Doc → _ Nat").unwrap_err();
    assert_eq!(code, "E-NOT-A-TYPE");
    assert!(notes.iter().any(|n| n.contains("`{_} Int`")), "{notes:?}");
}

#[test]
fn a_row_hole_in_a_program_is_refused() {
    for source in [
        "def bad (n: Nat): {_} Nat := n\n",
        "ability Tick where\n  tick: () -> {Tick} Nat\n\ndef bad (n: Nat): {Tick | _} Nat := n\n",
    ] {
        let codes = with_session(STACK, Session::for_stack, |session| {
            match session.load("bad.sw", source) {
                Ok(_) => Vec::new(),
                Err(ds) => ds.iter().map(|d| d.code.to_string()).collect::<Vec<_>>(),
            }
        });
        assert!(
            codes.iter().any(|c| c == "E-ABILITY"),
            "{source}: {codes:?}"
        );
    }
}

/// A constructor named on its own filters like a definition does (SW-4950):
/// only the declarations whose statements mention it are listed, not every
/// declaration.
#[test]
fn a_constructor_mention_keeps_only_the_statements_naming_it() {
    const CTORS: &str = "\
theorem withSome (n: Nat): Some n = Some n := byComputing

theorem withNone: (None: Option Nat) = None := byComputing

theorem plainNat (n: Nat): n = n := byComputing

theorem plainBool (b: Bool): b = b := byComputing
";
    let found = |query: &str| {
        with_session(STACK, Session::for_stack, |session| {
            session.load("ctors.sw", CTORS).expect("the file checks");
            let report = (session.search(query, &Options::default(), &Scope::File))
                .unwrap_or_else(|d| panic!("{query}: {} {}", d.code, d.message));
            names(&report)
        })
    };
    assert_eq!(found("Some"), ["withSome"]);
    assert_eq!(found("None"), ["withNone"]);
    assert_eq!(found("Some _ = _"), ["withSome"]);
}

/// A type's name with none or only the first of its arguments is the type
/// at any others, on its own and inside a pattern (SW-8331: it was
/// `E-ARITY`). An `auto` parameter is left open too, and more arguments
/// than a type has are still an error.
#[test]
fn a_type_named_without_its_arguments_is_the_type_at_any() {
    const TYPES: &str = "\
import Std (List, Nat, Option, Text)

type Total (row: Type) (a: Type) = { of: List row → a }

type Keyed (k: Type) [auto eq: DecEq k] = { keys: List k }

theorem ofKeyed (keyed: Keyed Nat): keyed = keyed := byComputing

theorem ofTotal (total: Total Text Nat): total = total := byComputing

theorem ofOther (total: Total Nat Nat): total = total := byComputing

theorem inside (total: Option (Total Text Nat)): total = total := byComputing

theorem without (n: Nat): n = n := byComputing

def toNat (total: Total Text Nat): Nat := total.of []
";
    let found = |query: &str| {
        with_session(STACK, Session::for_stack, |session| {
            session.load("types.sw", TYPES).expect("the file checks");
            let options = Options {
                within: vec!["Main".to_string()],
                ..Options::default()
            };
            (session.search(query, &options, &Scope::File))
                .map(|report| {
                    let mut names = names(&report);
                    names.sort();
                    names
                })
                .map_err(|d| d.code.to_string())
        })
    };
    let all = found("Total _ _, \"of\"").unwrap();
    assert!(all.contains(&"ofTotal".to_string()), "{all:?}");
    assert_eq!(found("Total, \"of\"").unwrap(), all);
    assert_eq!(
        found("Total → Nat").unwrap(),
        found("Total _ _ → Nat").unwrap()
    );
    assert!(found("Total → Nat").unwrap().contains(&"toNat".to_string()));
    let texts = found("(_: Total Text) = _").unwrap();
    assert!(texts.contains(&"ofTotal".to_string()), "{texts:?}");
    assert!(!texts.contains(&"ofOther".to_string()), "{texts:?}");
    let options = found("(_: Option Total) = _").unwrap();
    assert!(options.contains(&"inside".to_string()), "{options:?}");
    let keyed = found("Keyed, \"of\"").unwrap();
    assert!(keyed.contains(&"ofKeyed".to_string()), "{keyed:?}");
    assert!(found("Total _ _ _ → Nat").is_err());
}

/// The helpers a `partial` definition generates (`f.description`,
/// `f.recur`, `f.body`, `f.Request`, `f.Response`) aren't results, unless
/// `--all` asks for them (SW-4957).
#[test]
fn a_partial_definitions_helpers_are_hidden_unless_all() {
    const PARTIAL: &str = "\
def loopCount (n: Nat): {Partial} Nat :=
  if n ≤ 1 then 0 else 1 + loopCount (n - 1)
";
    let names = |all: bool| -> Vec<String> {
        with_session(STACK, Session::for_stack, |session| {
            session.load("loop.sw", PARTIAL).expect("the file checks");
            let options = Options {
                all,
                ..Options::default()
            };
            let report = session
                .search("\"loopCount\"", &options, &Scope::File)
                .map_err(|d| d.code.to_string())
                .expect("searches");
            report.results.iter().map(|r| r.name.clone()).collect()
        })
    };
    assert_eq!(names(false), ["Main.loopCount"]);
    let all = names(true);
    for helper in [
        "description",
        "recur",
        "body",
        "Request.loopCount.request",
        "Response",
    ] {
        assert!(all.contains(&format!("Main.loopCount.{helper}")), "{all:?}");
    }
}

/// The values the evaluator copies into closure environments while
/// searching for a chain of `arrows` arrows, in a file of `defs` two-place
/// functions. Counted on the searching thread, so tests sharing a process
/// don't disturb it.
fn values_copied_searching_a_chain(arrows: usize, defs: usize) -> u64 {
    let source: String = (0..defs)
        .map(|i| format!("def f{i} (a: Nat) (b: Nat): Nat := a\n\n"))
        .collect();
    let query = vec!["Nat"; arrows].join(" → ");
    with_session(STACK, Session::for_stack, |session| {
        session.load("chain.sw", &source).expect("the file checks");
        stitchwort_core::env_metrics::turn_on();
        let before = stitchwort_core::env_metrics::values_copied();
        let outcome = session.search(&query, &Options::default(), &Scope::File);
        assert!(outcome.is_ok() || outcome.is_err_and(|d| d.code.starts_with("E-")));
        stitchwort_core::env_metrics::values_copied() - before
    })
}

/// A pattern that is a long chain of arrows is opened a fixed number of
/// times, not once per candidate (SW-4969). Opening its `n` binders one
/// closure at a time copies about `n²/2` values, so opening it per
/// candidate multiplied that by the candidates: 10,000 arrows ran past
/// 100 s. Measured in values copied rather than seconds, so a loaded
/// machine can't fail it (SW-6471). The search is still quadratic in the
/// chain, the same with or without the file's candidates: about 92
/// openings' worth, 46 M values at 1,000 arrows, 4.0 times that at twice
/// the arrows. The guards: under 150 openings in all, 30 more candidates
/// adding less than one, and doubling the chain multiplying the copying by
/// under 4.5. It doesn't see the printer's walks, which copy no
/// environments.
#[test]
fn a_long_chain_of_arrows_is_searched_promptly() {
    const ARROWS: usize = 1000;
    let one_opening = (ARROWS * ARROWS / 2) as u64;
    let alone = values_copied_searching_a_chain(ARROWS, 0);
    let with_candidates = values_copied_searching_a_chain(ARROWS, 30);
    let half = values_copied_searching_a_chain(ARROWS / 2, 30);
    println!(
        "{ARROWS} arrows: {alone} values copied alone, {with_candidates} with 30 candidates; {half} at {} arrows",
        ARROWS / 2
    );
    assert!(
        alone < 150 * one_opening,
        "{ARROWS} arrows copied {alone} values, over 150 openings of the chain (92 after SW-4969)"
    );
    assert!(
        with_candidates.saturating_sub(alone) < one_opening,
        "30 candidates copied {} more values than none, over one opening of the chain ({one_opening})",
        with_candidates.saturating_sub(alone)
    );
    assert!(
        with_candidates < 9 * half / 2,
        "doubling the chain to {ARROWS} arrows took the values copied from {half} to {with_candidates}: more than quadratic"
    );
}

/// Searching for `x = x` meets `pick`'s own equation, `pick False e = fastPow
/// 40 3 e`: with `e` unknown, each of the 40 levels squares a number under a
/// test it can't decide, heading for 3^(2^40) in a few hundred steps. The
/// attempt's limit on steps didn't stop that, and the search took all of the
/// machine's memory (SW-7631). The search may do 8 G words of big-number work
/// here, under a second's, with its numbers under a megabyte: without a bound
/// of its own it fails there, before it takes memory.
#[test]
fn a_candidate_that_computes_a_huge_number_is_given_up() {
    let source = "\
def fastPow: (fuel: Nat) → (b: Nat) → (e: Nat) → Nat
  | Zero, _, _ => 1
  | Succ fuel, b, e => if e == 0 then 1 else fastPow fuel (b * b) (e / 2)

def pick: (small: Bool) → (e: Nat) → Nat
  | True, _ => 0
  | False, e => fastPow 40 3 e

theorem same ∀ (x: Nat): x = x := byComputing
";
    with_session(STACK, Session::for_stack, |session| {
        session
            .load("squaring.sw", source)
            .expect("the file checks");
        let elab = &mut session.elab;
        (elab.generate_deferred_equations()).expect("the equations");
        let candidates = elab.search_candidates(&|_, path| path.starts_with("Main."));
        let named = |name: &str| (candidates.iter()).any(|c| c.item.path(&elab.ev()) == name);
        assert!(named("Main.pick.eq2"), "no equation to try");
        let same = (candidates.iter())
            .find_map(|c| match c.item {
                Item::Def(id) if c.item.path(&elab.ev()) == "Main.same" => Some(id),
                _ => None,
            })
            .expect("the theorem");
        let pattern = (elab.theorem_pattern(same, Side::Conclusion, None)).expect("a pattern");
        let opts = Opts {
            mode: Mode::Plain,
            anywhere: false,
            iff: None,
            filter: true,
            deadline: None,
        };
        let budget = &elab.kernel.machine.budget;
        // A candidate's attempt takes running out of words as its own answer,
        // so one more word is asked for at the end.
        let search = || {
            let found = elab.search(&[pattern], &candidates, &opts, &|_| true);
            budget.number_words(|| 1).map(|()| found)
        };
        let found = (budget.limited_words(8_000_000_000, search).unwrap())
            .expect("the search computed the huge number");
        assert!(found.hits.iter().any(|h| h.item == Item::Def(same)));
    });
}
