//! A failed comparison test shows both sides (SW-216), with the built
//! command, on a file written to a temporary folder.

use std::path::Path;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const SOURCE: &str = r#"import Std (List)

def part1 (n: Nat): Nat := n + 1

test "equal" := part1 1 == 2
test "part 1 on the example" := part1 1 == 3
test "not equal" := part1 1 != 2
test "less" := part1 5 < 3
test "greater or equal" := 2 >= part1 5
test "greater" := 1 > part1 5
test "proposition" := part1 1 = 3
test "long value" := List.range 0 1000 == []
test "huge value" := List.range 0 100000 == []
test "not a comparison" := List.all [1, 2, 3] (n => n < 3)
"#;

fn folder(name: &str) -> PathBuf {
    folder_with(name, SOURCE)
}

fn folder_with(name: &str, source: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("stitchwort-failures-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("t.sw"), source).unwrap();
    dir
}

fn run(dir: &Path, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("test")
        .arg("t.sw")
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    String::from_utf8(output.stdout).unwrap()
}

/// SW-5946: `test` takes several file targets as `check` does, testing each
/// and failing if any target fails.
#[test]
fn several_file_targets_are_tested_and_a_failure_fails_the_run() {
    let dir = folder("several");
    std::fs::write(dir.join("a.sw"), "namespace A\n\ntest \"first\" := 1 = 1\n").unwrap();
    std::fs::write(
        dir.join("b.sw"),
        "namespace B\n\ntest \"second\" := 2 = 2\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["test", "a.sw", "b.sw", "--no-cache"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(stdout.contains("✓ first"), "{stdout}");
    assert!(stdout.contains("✓ second"), "{stdout}");

    std::fs::write(
        dir.join("b.sw"),
        "namespace B\n\ntest \"second\" := 2 = 3\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["test", "a.sw", "b.sw", "--no-cache"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(!output.status.success(), "{stdout}");
    assert!(stdout.contains("✓ first"), "{stdout}");
    assert!(stdout.contains("second"), "{stdout}");
}

#[test]
fn a_failed_comparison_shows_both_sides() {
    let dir = folder("sides");
    insta::assert_snapshot!("failed_comparisons", run(&dir, &["--no-cache"]));
}

#[test]
fn a_cached_failure_still_shows_both_sides() {
    let dir = folder("cached");
    let first = run(&dir, &[]);
    let second = run(&dir, &[]);
    assert!(second.contains("cached"), "{second}");
    // Only the "ran" / "cached" column and the summary differ.
    let lines = |s: &str| -> Vec<String> {
        s.lines()
            .filter(|l| l.contains("left:") || l.contains("right:"))
            .map(str::to_string)
            .collect()
    };
    assert_eq!(lines(&first), lines(&second));
    assert!(!lines(&second).is_empty());
}

/// Tests run on the fast runtime by default and on the reference evaluator
/// with `--reference` (SW-412): the same outcomes and failures, and each
/// runner's results are cached apart.
#[test]
fn the_reference_evaluator_gives_the_same_results() {
    let dir = folder("reference");
    let fast = run(&dir, &[]);
    let reference = run(&dir, &["--reference"]);
    assert!(!reference.contains("cached"), "{reference}");
    assert_eq!(fast, reference);
    assert!(run(&dir, &["--reference"]).contains("cached"));
}

/// What a failure says about the part of the test that is false (D601):
/// through `let`s and `&&`, with where the first difference of two lists or
/// texts is.
const PARTS: &str = r##"import Std (List, Option, Text)

def part1 (n: Nat): Nat := n + 1
def nums (n: Nat): List Nat := [1, 2, n]

type Point = { x: Nat, y: Nat }
type Item = { id: Text, tags: List Nat }
type Shape = | Circle (r: Nat) | Square (side: Nat)

def item (n: Nat): Item := { id = "x", tags = [1, 2, n] }

test "let block" :=
  let a := part1 1
  let b := a + 5
  b == 3
test "and" := part1 1 == 2 && part1 2 == 4
test "and, first false" := part1 1 == 5 && part1 2 == 4
test "and three" := part1 1 == 2 && part1 2 == 3 && part1 3 == 5
test "and, a proposition" := part1 1 == 2 && 7 < 3
test "and let" :=
  let a := part1 1
  a == 2 && a < 1
test "and, not a comparison" := part1 1 == 2 && List.all [1, 2] (n => n < 2)
test "list" := nums 4 == [1, 2, 3]
test "list shorter" := nums 3 == [1, 2]
test "list longer" := [1] == nums 3
test "text" := "hello world" == "hello there"
test "text prefix" := "hello" == "hello!"
test "record" := ({ x = 1, y = 2 } : Point) == { x = 1, y = 3 }
test "option" := (Option.Some 1) == Option.None
test "list of lists" := [[1, 2], [3]] == [[1, 2], [4]]
test "long list, late difference" := List.range 0 1000 == List.append (List.range 0 500) (List.range 0 500)
test "long and" := List.range 0 1000 == List.range 0 1000 && List.range 0 300 == List.range 0 299
test "unequal, so no difference" := nums 3 != nums 3
test "and, a bracketed operand" := part1 1 == 2 && (nums 3).length == 2
test "nested records in lists" := [item 3] == [item 4]
test "second record, deep path" := [item 3, item 3] == [item 3, item 5]
test "constructor mismatch" := [Shape.Circle 1] == [Shape.Square 1]
test "constructor mismatch in a tuple" := (Option.Some 1, Option.Some 2) == (Option.Some 1, Option.None)
test "constructor field" := Option.Some (item 3) == Option.Some (item 9)
test "list length mismatch inside a record" := item 3 == { id = "x", tags = [1, 2, 3, 4] }
test "tuple part" := (1, [2, 3], "a") == (1, [2, 4], "a")
test "text in a record" := ({ id = "abc", tags = [] } : Item) == { id = "abd", tags = [] }
test "text lines" := "one\ntwo\nthree" == "one\n2\nthree\nfour"
test "a game frame, shown as lines" := Text.join ["+--------+", "|  .  @  |", "|  .     |", "+--------+"] '\n' == Text.join ["+--------+", "|  .     |", "|  .  @  |", "+--------+"] '\n'
test "long text, excerpt" := Text.join (List.replicate 20 "abc") ' ' == Text.join (List.append (List.replicate 10 "abc") (List.replicate 10 "abd")) ' '
test "a long frame, shown whole" :=Text.join (List.replicate 30 (Text.join (List.replicate 30 "#.") ' ')) '\n' == Text.join (List.append (List.replicate 29 (Text.join (List.replicate 30 "#.") ' ')) ["end"]) '\n'
"##;

#[test]
fn a_failed_test_names_the_false_part_and_where_values_differ() {
    let dir = folder_with("parts", PARTS);
    insta::assert_snapshot!("failed_parts", run(&dir, &["--no-cache"]));
}

/// SW-8255: a test that is false for an item of a list names the item, and
/// shows what its comparison came to, also through a function of the
/// program's.
const ITEMS: &str = r##"import Std (Array, Fail, List, Nat, Set, Text)

type Order = { id: Nat, lines: List Nat }

def Order.fine (order: Order): Bool := order.lines.length < 3 && order.lines.all (line => line > 0)
def small (n: Nat): Bool := n < 3
def allSmall (numbers: List Nat): Bool := numbers.all small
def odd (n: Nat): {Fail} Bool := if n == 0 then Fail.fail "zero" else n % 2 == 1

test "all" := [1, 2, 3, 4].all (n => n < 3)
test "all, equal" := [[1], [2, 3]].all (list => list.length == 1)
test "all, one of two" := [1, 2].all (n => n > 0 && n != 2)
test "all, a proposition" := [1, 2].all (n => n > 0 ∧ n = 1)
test "all, by name" := [1, 2, 3].all small
test "all, not a comparison" := [True, False].all (x => x)
test "all of all" := [[1, 2], [3, 0]].all (list => list.all (n => n > 0))
test "a helper" := allSmall [1, 5]
test "records" := [{ id = 1, lines = [2] }, { id = 2, lines = [4, 0] }].all .fine
test "under a let" :=
  let limit := 2
  [1, 2].all (n => n < limit)
test "an operand" := small 1 && [7].all small
test "characters" := "aBc".all (char => char != 'B')
test "not strict" := [9].all (n => 10 <= n)
test "strict, a numeral" := [9].all (n => n > 10)
test "an array" := [3, 4].toArray.all (n => n < 4)
test "a let's value" :=
  let fine := [1, 2].all small && [5].all small
  fine
test "a long item" := [List.range 0 1000].all (list => list.isEmpty)
test "any" := [1, 2, 3].any (n => n > 5)
test "any of one" := [1].any (n => n > 5)
test "any of none" := ([]: List Nat).any (n => n > 5)
test "a set" := [1, 2].toSet.all (n => n == 1)
test "not" := !([1, 2].all (n => n < 3))
test "may fail" := [1, 2].all odd
"##;

#[test]
fn a_failed_all_names_the_item_and_shows_its_comparison() {
    let dir = folder_with("items", ITEMS);
    let shown = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_items", shown);
    // Every runner explains a failure alike.
    assert_eq!(shown, run(&dir, &["--no-cache", "--reference"]));
}

/// SW-8271: a test that performs `Fail` or runs partial code is explained as
/// one that does neither: through what it computes first, and through the
/// functions it calls that may fail.
const PERFORMING: &str = r##"import Std (Fail, List, Nat, Text, Throw)

type Order = { id: Nat, lines: List Nat }

def Order.fine (order: Order): Bool := order.lines.length < 3 && order.lines.all (line => line > 0)
def digit (c: Text): {Fail} Nat := c.toNatOrFail
def order (c: Text): {Fail} Order := { id = c.toNatOrFail, lines = [1, c.toNatOrFail] }
def odd (n: Nat): {Fail} Bool := if n == 0 then Fail.fail "zero" else n % 2 == 1
def bothOdd (a b: Text): {Fail} Bool := odd (digit a) && odd (digit b)
def ordersFine (texts: List Text): {Fail} Bool :=
  let orders := texts.map order
  orders.all .fine
def steps: Nat → {Partial} Nat
  | 0 => 0
  | n => 1 + steps (n - 1)
def quick (n: Nat): {Partial} Bool := steps n < 3

test "of a parsed order" := (order "0").lines.all (n => n > 0)
test "under a let" :=
  let parsed := order "0"
  parsed.id == 0 && parsed.lines.all (n => n > 0)
test "a check that may fail" := [1, 3, 4].all odd
test "in a lambda" := [1, 3, 4].all (n => odd n)
test "two that may fail" := bothOdd "3" "4"
test "a helper" := ordersFine ["1", "0"]
test "any" := [2, 4].any odd
test "a match" := match digit "3" with
  | 3 => [1, 2].all (n => n < 2)
  | _ => False
test "throws, handled" := Throw.toResult (() => if digit "3" == 3 then Throw.throw "late" else 4) == Ok 4
test "partial, under a let" :=
  let count := steps 3
  [1, 2, 3].all (n => n < count)
test "partial, in a lambda" := [1, 2, 3].all (n => steps n < 3)
test "partial, a helper" := quick 1 && quick 5
test "partial, and may fail" := [1, 2].all (n => steps (digit "3") < n)
test "fails" := (order "x").lines.all (n => n > 0)
"##;

#[test]
fn a_failed_test_that_performs_abilities_is_explained() {
    let dir = folder_with("performing", PERFORMING);
    let shown = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_performing", shown);
    for runner in ["--reference", "--machine"] {
        assert_eq!(shown, run(&dir, &["--no-cache", runner]), "{runner}");
    }
}

/// SW-8271: a failing test is followed through `!`, `||`, an `if` and a
/// `match`, and into the sets and maps it asks something of.
const BRANCHES: &str = r##"import Std (List, Map, Nat, Option, Result, Set, Text)

def parity (n: Nat): Bool := match n % 2 with
  | 0 => False
  | _ => n < 10
def isFree (status: Nat) (body: Text): Bool := if status == 200 then body == "free" else False
def succeeded (answer: Result Nat Text): Bool := match answer with
  | Ok status => status == 200
  | Err _ => False
def isClosed (status: Nat): Bool := status == 404 || status == 410 || status > 499

test "not" := !([1, 2].all (n => n < 3))
test "not, a comparison" := ¬(1 + 1 = 2)
test "or" := 1 == 2 || 2 == 3
test "or, propositions" := 1 = 2 ∨ 2 = 3
test "or, in a helper" := isClosed 200
test "if" := if 2 == 2 then 3 == 4 else True
test "if, a constant" := isFree 409 "free"
test "if, a comparison" := isFree 200 "taken"
test "match, a comparison" := succeeded (Ok 404)
test "match, a constant" := succeeded (Err "gone")
test "match on a number" := parity 13
test "match on a number, a constant" := parity 2
test "and, then a match" := parity 3 && parity 4
test "a set" := [1, 2].toSet.all (n => n == 1)
test "a set, any" := [1, 2].toSet.any (n => n == 3)
test "a map" := [(1, 2), (3, 4)].toMap.all (key value => value < 4)
test "a map, any" := [(1, 2), (3, 4)].toMap.any (key value => value < key)
test "an option" := (Some 3).all (n => n < 3)
"##;

#[test]
fn a_failed_test_is_followed_through_its_branches() {
    let dir = folder_with("branches", BRANCHES);
    let shown = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_branches", shown);
    assert_eq!(shown, run(&dir, &["--no-cache", "--reference"]));
}

/// SW-8281: a false `∈`, `∉` or `contains` shows the item and the collection.
const MEMBERS: &str = r##"import Std (List, Map, Nat, NonEmptyList, Set, Text)

def primes: List Nat := [2, 3, 5]
def isPrime (n: Nat): Bool := n ∈ primes
def ages: Map Text Nat := [("ann", 41), ("bob", 7)].toMap

test "in a literal" := 3 ∈ [1, 2]
test "in a definition" := 4 ∈ primes
test "in a helper" := isPrime 3 && isPrime (2 + 2)
test "of a list" := [2, 9].all (n => n ∈ primes)
test "in a set" := 3 ∈ [1, 2].toSet
test "in a map" := "cat" ∈ ages
test "in a non-empty list" := 3 ∈ NonEmptyList.singleton 1
test "in none" := 3 ∈ ([]: List Nat)
test "contains" := primes.contains (2 * 2)
test "not in" := 2 ∉ primes
test "not in a set" := 2 ∉ [1, 2].toSet
test "in, and more" := 2 ∈ primes ∧ 9 ∈ primes
"##;

#[test]
fn a_failed_membership_shows_the_collection() {
    let dir = folder_with("members", MEMBERS);
    let shown = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_members", shown);
    assert_eq!(shown, run(&dir, &["--no-cache", "--reference"]));
}

/// SW-8305: a set is shown as `Set.fromList` of its items wherever it stands
/// in a value, and is compared whole.
const SETS: &str = r##"import Std (List, Map, Nat, Option, Set, Text)

type Room = { name: Text, seats: Set Nat }

def seats: Set Nat := [2, 1].toSet

test "a set" := seats == [1, 3].toSet
test "in an option" := Some seats == Some [1].toSet
test "in a record" := { name = "a", seats } == ({ name = "a", seats = Set.empty }: Room)
test "in a list" := [seats] == []
test "in a map" := [(1, seats)].toMap == Map.empty
test "of pairs" := [(1, "a")].toSet == Set.empty
test "of many" := (List.range 0 12).toSet == Set.empty
test "a map in an option" := Some [(1, 2)].toMap == None
"##;

#[test]
fn a_set_inside_a_value_is_shown_by_its_items() {
    let dir = folder_with("sets", SETS);
    let shown = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_sets", shown);
    assert_eq!(shown, run(&dir, &["--no-cache", "--reference"]));
}

/// SW-8315: two maps or sets are shown by their first entries, so where those
/// are alike the message says which entry they differ in.
const LONG_COLLECTIONS: &str = r##"import Std (List, Map, Nat, Set, Text)

type Stock = { name: Text, counts: Map Nat Text }

def upTo (n: Nat): Set Nat := (List.range 0 n).toSet
def counted (n: Nat): Map Nat Text := (List.range 0 n).map (k => (k, "a")) |> .toMap

test "one set has more" := upTo 12 == upTo 15
test "an item each" := (upTo 12).insert 40 == (upTo 12).insert 50
test "a key with two values" := counted 12 == (counted 12).insert 10 "b"
test "a key more" := (counted 12).insert 30 "c" == counted 12
test "in a record" := { name = "x", counts = counted 12 } == ({ name = "x", counts = counted 11 }: Stock)
test "told apart by what is shown" := upTo 12 == ((upTo 12).insert 40).remove 0
test "a text of one letter" := ["a", "b"] == ["a", ""]
test "a character" := ['a', 'b'] == ['a', 'c']
"##;

#[test]
fn two_long_collections_say_which_entry_differs() {
    let dir = folder_with("long-collections", LONG_COLLECTIONS);
    let shown = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_long_collections", shown);
    assert_eq!(shown, run(&dir, &["--no-cache", "--reference"]));
}

/// SW-3736: a failing `match` shows the comparison of the arm that ran,
/// as a comparison written outside the `match` does.
const MATCHES: &str = r##"import Std (List, Result)

type Tree = { kids: List Nat }

def parse (n: Nat): Result Tree Text :=
  if n == 0 then Err "zero" else Ok { kids = [n, n] }

def dump (t: Tree): List Nat := t.kids

test "ok arm" := match parse 3 with
  | Ok tree => dump tree == [3, 4]
  | Err _ => False
test "err arm" := match parse 0 with
  | Ok tree => dump tree == [0]
  | Err why => why == "fine"
test "greater" := match parse 3 with
  | Ok tree => tree.kids.length > 5
  | Err _ => True
test "under a let" := let expected := [3]; match parse 3 with
  | Ok tree => dump tree == expected
  | Err _ => False
test "in a conjunction" := 1 == 1 && match parse 3 with
  | Ok tree => dump tree == []
  | Err _ => False
test "an arm that isn't a comparison" := match parse 0 with
  | Ok tree => dump tree == [0]
  | Err _ => False
"##;

#[test]
fn a_failed_match_shows_the_comparison_of_the_arm_that_ran() {
    let dir = folder_with("matches", MATCHES);
    let out = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_matches", &out);
    let cached = run(&dir, &[]);
    let again = run(&dir, &[]);
    assert!(again.contains("cached"), "{again}");
    let lines = |s: &str| -> Vec<String> {
        s.lines()
            .filter(|l| l.contains("left:") || l.contains("right:") || l.contains("in: "))
            .map(str::to_string)
            .collect()
    };
    assert_eq!(lines(&cached), lines(&again));
}

/// SW-1000: `Float`s inside a list or a record print as literals, as a lone
/// one does, not as `{ bits = …, valid = ?1 }`.
#[test]
fn floats_inside_data_print_as_literals() {
    let source = "import Std (List, Float)\n\n\
                  type Stop = { name: Text, at: Float }\n\n\
                  test \"floats\" := ([0.5, 1.5]: List Float) == [0.5, 2.5]\n\
                  test \"stops\" := [{ name = \"a\", at = 0.5 }] == [{ name = \"a\", at = 0.25 }]\n";
    let dir = folder_with("floats", source);
    let out = run(&dir, &["--no-cache"]);
    assert!(out.contains("left:  [0.5, 1.5]"), "{out}");
    assert!(out.contains("at = 0.5"), "{out}");
    assert!(!out.contains("bits"), "{out}");
}

/// SW-7778: bytes that are the UTF-8 of a text are shown as the text, in
/// the sides and where they first differ; other bytes as a length and hex.
/// A symbol in a text is itself, not an escape.
#[test]
fn bytes_that_read_as_text_are_shown_as_text() {
    let source = r#"import Std (Bytes, Http, List, Text)

test "a response" := Http.ok "free" == Http.ok "full"
test "a body" := "{\"free\":[{\"start\":480,\"finish\":540}],\"who\":\"ada\"}".utf8 == "{\"free\":[],\"who\":\"ada\"}".utf8
test "not text" := Bytes.fromNats [255, 0, 13] == Bytes.fromNats [255, 1, 13]
test "long and not text" := Bytes.fromNats (List.range 200 230) == Bytes.fromNats (List.range 200 231)
test "a symbol" := "start < finish ∧ finish ≤ 1440 → fine" == "é"
"#;
    let dir = folder_with("bytes", source);
    let out = run(&dir, &["--no-cache"]);
    for expected in [
        "body = \"\\\"free\\\"\".utf8",
        "first difference at .body[2]: 'r' vs 'u'",
        "left:  \"{\\\"free\\\":[{\\\"start\\\":480,\\\"finish\\\":540}],\\\"who\\\":\\\"ada\\\"}\".utf8",
        "first difference at [9]: '{' vs ']'",
        "left:  <3 bytes: ff 00 0d>",
        "first difference at [1]: 00 vs 01",
        "left:  <30 bytes: c8 c9 ca cb cc cd ce cf d0 d1 d2 d3 d4 d5 d6 d7 …>",
        "first difference at [30]: left ends, right has e6 (left has 30 bytes, right has 31 bytes)",
        "left:  \"start < finish ∧ finish ≤ 1440 → fine\"",
    ] {
        assert!(out.contains(expected), "no {expected:?} in:\n{out}");
    }
    assert!(!out.contains("toList"), "{out}");
    assert!(!out.contains("\\u{"), "{out}");
}

/// SW-7783: a value whose type has a `Show` written by hand is printed by
/// it, in the sides and where they differ, so what the `Show` leaves out
/// (a secret) isn't printed; two that are shown alike are said to differ
/// in a part that isn't shown. A type without one keeps its structure.
#[test]
fn a_hand_written_show_is_how_a_value_is_printed() {
    let source = r#"import Std (List, Show, Text)

type Token = { owner: Text, secret: Text }

instance Token.instShow: Show Token := Show.fromText (token => "${token.owner}: ***")

type Plain = { owner: Text, secret: Text }

type Call = { path: Text, token: Token }

test "shown differently" :=
  ([{ owner = "ada", secret = "s3cret" }]: List Token) == [{ owner = "bob", secret = "hunter2" }]
test "shown alike" :=
  ({ path = "/a", token = { owner = "ada", secret = "s3cret" } }: Call)
    == { path = "/a", token = { owner = "ada", secret = "hunter2" } }
test "no show" := ({ owner = "ada", secret = "one" }: Plain) == { owner = "ada", secret = "two" }
"#;
    let dir = folder_with("shows", source);
    let out = run(&dir, &["--no-cache"]);
    for expected in [
        "left:  [ada: ***]",
        "right: [bob: ***]",
        "first difference at [0]: ada: *** vs bob: ***",
        "left:  { path = \"/a\", token = ada: *** }",
        "first difference at .token: the two are shown alike, and differ in a part that isn't shown (.secret)",
        "left:  { owner = \"ada\", secret = \"one\" }",
        "first difference at .secret[0]: 'o' vs 't'",
    ] {
        assert!(out.contains(expected), "no {expected:?} in:\n{out}");
    }
    for secret in ["s3cret", "hunter2"] {
        assert!(!out.contains(secret), "{secret} in:\n{out}");
    }
}

#[test]
fn a_cached_failure_still_names_the_false_part() {
    let dir = folder_with("parts-cached", PARTS);
    let first = run(&dir, &[]);
    let second = run(&dir, &[]);
    assert!(second.contains("cached"), "{second}");
    let lines = |s: &str| -> Vec<String> {
        s.lines()
            .filter(|l| l.contains("in: ") || l.contains("first difference"))
            .map(str::to_string)
            .collect()
    };
    assert_eq!(lines(&first), lines(&second));
    assert!(!lines(&second).is_empty());
}

/// Tests that run partial code (D1183): stepped as a partial `main` is, on
/// either runner, with plain pass or fail results, cached like any test.
const PARTIAL: &str = r#"def collatzSteps: Nat -> {Partial} Nat
  | 0 => 0
  | 1 => 0
  | n => 1 + collatzSteps (if n % 2 == 0 then n / 2 else 3 * n + 1)

def check27(): {Partial} Bool := collatzSteps 27 == 111

test "27 takes 111 steps" := collatzSteps 27 == 111
test "through a partial helper" := check27 ()
test "a block" :=
  let steps := collatzSteps 6
  steps == 8 && collatzSteps 1 == 0
test "a wrong claim fails" := collatzSteps 27 == 110
test "a total test beside them" := 1 + 1 == 2
"#;

#[test]
fn partial_tests_pass_or_fail_on_both_runners_and_are_cached() {
    let dir = folder_with("partial", PARTIAL);
    let fast = run(&dir, &[]);
    let reference = run(&dir, &["--reference"]);
    let expected = "  ✓ 27 takes 111 steps        ran
  ✓ through a partial helper  ran
  ✓ a block                   ran
  ✗ a wrong claim fails       ran  (`==` is False)
      left:  111
      right: 110
  ✓ a total test beside them  ran
5 test(s): 4 passed, 1 failed (0 from the cache)
";
    assert_eq!(fast, expected);
    assert_eq!(reference, expected);
    let again = run(&dir, &[]);
    assert!(again.contains("(5 from the cache)"), "{again}");
}

/// SW-7866: a partial test says what a total one does. The operand after a
/// false one isn't computed, so the loop there is never run.
const PARTIAL_PARTS: &str = r#"import Std (Fail, List)

def steps: Nat -> {Partial} Nat
  | 0 => 0
  | n => 1 + steps (n - 1)

def loop (n: Nat): {Partial} Nat := loop (n + 1)

def digit (c: Text): {Fail} Nat := c.toNatOrFail

test "sides" := steps 3 == 4
test "list" := [steps 1, steps 2] == [1, 3]
test "and, second" := steps 1 == 1 && steps 2 == 3
test "and, first, a loop after" := steps 1 == 2 && loop 0 == 3
test "let" :=
  let a := steps 2
  a == 2 && a < 1
test "throws" := steps (digit "x") == 3
test "may fail, but is wrong" := steps (digit "3") == 4
"#;

#[test]
fn a_failed_partial_test_shows_its_sides() {
    let dir = folder_with("partial-parts", PARTIAL_PARTS);
    let fast = run(&dir, &["--no-cache"]);
    insta::assert_snapshot!("failed_partial_parts", fast);
    assert_eq!(fast, run(&dir, &["--reference", "--no-cache"]));
}

/// Computing a side of a partial test apart, for its failure, leaves the
/// test's `?` as the test itself reads it.
#[test]
fn a_goal_in_a_partial_test_keeps_its_type() {
    let source = "def steps: Nat -> {Partial} Nat\n  | 0 => 0\n  | n => 1 + steps (n - 1)\n\n\
                  test \"hole\" := steps 3 == ?\n";
    let dir = folder_with("partial-goal", source);
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["test", "t.sw", "--no-cache"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let shown = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(shown.contains("⊢ Nat"), "{shown}");
}

/// Tests that call code that may fail or give up (D4044, D4045), with no
/// wrapper: one that fails is a failed test, saying why.
const MAY_FAIL: &str = r#"import Std (Abort, Fail)

def digit (c: Text): {Fail} Nat := c.toNatOrFail
def small (n: Nat): {Abort} Nat := if n > 9 then Abort.abort() else n
def steps: Nat -> {Partial} Nat
  | 0 => 0
  | n => 1 + steps (n - 1)

test "parses" := digit "7" == 7
test "parses, but is wrong" := digit "7" == 8
test "solves, but is wrong" :=
  let d := digit "7"
  d * 6 == 41
test "doesn't parse" := digit "x" == 7
test "gives up" := small 12 == 12
test "partial too" := steps (digit "x") == 3
test "partial, passes" := steps (digit "3") == 3
test "expecting the failure" := Fail.toResult (() => digit "x") == Err "expected a whole number, got 'x'"
"#;

/// Every runner gives the same outcomes and messages, a cached failure
/// keeps its message (D4044), and a test that is `False` shows its sides.
#[test]
fn tests_that_may_fail_fail_with_the_message_on_every_runner_and_from_the_cache() {
    let dir = folder_with("may-fail", MAY_FAIL);
    // A test that is `False` shows its sides, each computed on its own; one
    // that failed shows the message instead.
    let expected = "  ✓ parses                 ran
  ✗ parses, but is wrong   ran  (`==` is False)
      left:  7
      right: 8
  ✗ solves, but is wrong   ran  (`==` is False)
      left:  42
      right: 41
      in: d * 6 == 41  (t.sw:13:3)
  ✗ doesn't parse          ran  (failed: expected a whole number, got 'x')
  ✗ gives up               ran  (failed: gave up (`Abort`))
  ✗ partial too            ran  (failed: expected a whole number, got 'x')
  ✓ partial, passes        ran
  ✓ expecting the failure  ran
8 test(s): 3 passed, 5 failed (0 from the cache)
";
    for runner in ["--native", "--machine", "--reference"] {
        assert_eq!(run(&dir, &["--no-cache", runner]), expected, "{runner}");
    }
    run(&dir, &[]);
    let cached = expected
        .replace("  ran", "  cached")
        .replace("(0 from the cache)", "(8 from the cache)");
    assert_eq!(run(&dir, &[]), cached);
}

/// Checking never runs a test, so a test that loops forever (a bug, D1183)
/// can't hang `stitchwort check`.
#[test]
fn checking_never_runs_a_looping_test() {
    let dir = folder_with(
        "looping",
        "def spin (n: Nat): {Partial} Nat := spin (n + 1)\n\ntest \"loops\" := spin 0 == 0\n",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("check")
        .arg("t.sw")
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    assert!(output.status.success(), "{output:?}");
}

/// What `test --native` is checked on: passing, failing and partial tests,
/// and one that recurses too deeply for the machine (which hands it to the
/// reference evaluator, which reports it) but not for native code.
const NATIVE: &str = r#"import Std (List)

def collatzSteps: Nat -> {Partial} Nat
  | 0 => 0
  | 1 => 0
  | n => 1 + collatzSteps (if n % 2 == 0 then n / 2 else 3 * n + 1)

def deeper: Nat -> Nat
  | 0 => 0
  | Succ k => deeper k * 2

test "passes" := List.sum (List.range 0 100) == 4950
test "fails" := List.sum (List.range 0 100) == 4951
test "partial, passes" := collatzSteps 27 == 111
test "partial, fails" := collatzSteps 27 == 110
test "too deep" := deeper 3000000 == 0
"#;

/// `test --native` (SW-2543): the same outcomes and messages as
/// `test --machine`, except where native code's deeper recursion limit
/// (SW-2471) lets a test pass that runs out on the machine; and a cache of
/// its own.
#[test]
fn native_code_gives_the_machines_results_but_for_the_depth_limit_and_keeps_its_own_cache() {
    let dir = folder_with("native", NATIVE);
    let machine = run(&dir, &["--no-cache", "--machine"]);
    let native = run(&dir, &["--no-cache", "--native"]);
    assert!(machine.contains("1 ran out of resources"), "{machine}");
    assert!(!native.contains("ran out of resources"), "{native}");
    // Every other test has the same outcome.
    let others = |out: &str| -> Vec<String> {
        out.lines()
            .filter(|line| {
                line.contains("passes") || line.contains("fails") || line.contains("partial")
            })
            .map(str::to_owned)
            .collect()
    };
    assert_eq!(others(&machine), others(&native));

    // `--verbose` says what ran where, on standard error.
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["test", "t.sw", "--no-cache", "--native", "--verbose"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let notes = String::from_utf8(output.stderr).unwrap();
    assert!(notes.contains("native: compiled 5 test(s)"), "{notes}");
    assert!(
        notes.contains("native: 5 test(s) ran natively, 0 on the machine"),
        "{notes}"
    );
    assert_eq!(String::from_utf8(output.stdout).unwrap(), native);

    // Each runner's results are its own: a machine run doesn't satisfy a
    // native one, nor the reverse.
    let machine_first = run(&dir, &["--machine"]);
    assert!(
        machine_first.contains("(0 from the cache)"),
        "{machine_first}"
    );
    let native_first = run(&dir, &["--native"]);
    assert!(
        native_first.contains("(0 from the cache)"),
        "{native_first}"
    );
    // The machine's run kept 4 (running out isn't cached), native code's 5.
    assert!(run(&dir, &["--machine"]).contains("(4 from the cache)"));
    assert!(run(&dir, &["--native"]).contains("(5 from the cache)"));
}

/// The `test` file of the partial tests above, natively: each partial test
/// is stepped as the machine steps it.
#[test]
fn partial_tests_run_natively() {
    let dir = folder_with("partial-native", PARTIAL);
    assert_eq!(
        run(&dir, &["--no-cache", "--native"]),
        run(&dir, &["--no-cache", "--machine"])
    );
}

/// `test --native` keeps its native code between runs (SW-5142, as `run`
/// does since SW-5130): with the test results forgotten but the code kept,
/// a second run compiles no function.
#[test]
fn a_second_native_test_run_compiles_nothing() {
    if !cfg!(feature = "native") {
        return;
    }
    let dir = folder_with("native-code-cache", NATIVE);
    let notes = |dir: &Path| -> String {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["test", "t.sw", "--native", "--verbose"])
            .current_dir(dir)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        String::from_utf8(output.stderr).unwrap()
    };
    let first = notes(&dir);
    assert!(
        first.contains("native: compiled 5 test(s)") && !first.contains("; 0 functions compiled"),
        "{first}"
    );
    // Only the code stays: the tests run again.
    let code = std::fs::read(dir.join(".stitchwort/cache/native-code")).expect("code was kept");
    std::fs::remove_dir_all(dir.join(".stitchwort")).unwrap();
    std::fs::create_dir_all(dir.join(".stitchwort/cache")).unwrap();
    std::fs::write(dir.join(".stitchwort/cache/native-code"), code).unwrap();
    let second = notes(&dir);
    assert!(second.contains("; 0 functions compiled, "), "{second}");
}
