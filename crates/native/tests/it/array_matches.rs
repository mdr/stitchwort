//! Matches on `Array.get` and copies of arrays, which run without an
//! `Option` or a list in between (`stitchwort_rt::array_matches`): what each
//! gives at the first index, the last, one past it and numbers too big for a
//! word or an array, on elements that own cells and ones that don't. Used by
//! the native tests (against the machine), by the lowering tests (the
//! reference interpreter against the evaluator) and by `build --optimize`'s
//! (clang against Cranelift).

#![allow(dead_code)] // each binary uses some of these

const LINES: &str = r#"import Std (Array, IO, List, Nat, Option, Text)

type Pass = { name: Text, seats: List Nat }

def numbers: Array Nat := Array.fromList [10, 11, 12]

def passes: Array Pass :=
  Array.fromList [{ name = "a", seats = [1, 2] }, { name = "b", seats = [] }, { name = "c", seats = [3] }]

def big: Nat := 100000000000000000000000

def indices: List Nat := [0, 2, 3, 18446744073709551615, big]

--| An element that owns cells, matched where it is read.
def seatsAt (passes: Array Pass) (i: Nat): Text := match passes.get i with
  | Some pass => "${pass.name}${pass.seats}"
  | None => "none of ${passes.size}"

--| The array changes in place between the read and the match.
def replaceAt (array: Array a) (i: Nat) (x: a): (Array a, Option a) :=
  let old := array.get i
  let array := array.set i x
  match old with
    | Some y => (array.push y, Some y)
    | None => (array, None)

--| Two matches on one read, in two branches.
def twice (array: Array Nat) (i j: Nat): Nat :=
  let found := array.get i
  if j < 2 then match found with
    | Some x => x + j
    | None => j
  else match found with
    | Some x => x * j
    | None => array.size

--| Only whether there is one is asked.
def has (array: Array a) (i: Nat): Bool := match array.get i with
  | Some _ => True
  | None => False

--| Each side past its end alone.
def pair (xs: Array Nat) (ys: Array Pass) (i j: Nat): Text := match xs.get i, ys.get (j + 1) with
  | Some x, Some y => "${x}${y.name}"
  | None, Some y => "-${y.name}"
  | Some x, None => "${x}-"
  | None, None => "--"

--| The array is made for the read.
def ofMade (n i: Nat): Nat := match (Array.tabulate n (k => k * k)).get (i / 2) with
  | Some x => x + 1
  | None => 0

--| The array is made for the read, whose match comes after another array is
--| changed. The first array's variable shares a slot with the element's.
def laterOfMade (array: Array Nat) (i: Nat): Array Nat :=
  let found :=
    let made := Array.tabulate 3 (k => k * k + 1)
    made.get (made.size - i)
  let array := array.set 0 i
  match found with
    | Some x => array.set 1 x
    | None => array

--| Read inside a function value, from an array it captures.
def lookups (array: Array Nat) (wanted: List Nat): List Nat := wanted.map (i => match array.get (i - 1) with
  | Some x => x
  | None => 99)

def copied (array: Array a) (x: a): (Array a, Array a) :=
  let copy := array.copy
  (array, copy.set 0 x)

def lines: List Text :=
  [ "${indices.map (i => (numbers.copy.swap 0 i).toList)}"
  , "${indices.map (i => ((passes.copy.swap i 1).toList.map .name))}"
  , "${(numbers.copy.swap 1 1).toList}"
  , "${indices.map (i => seatsAt passes i)}"
  , "${indices.map (i => (replaceAt numbers.copy i 7).fst.toList)}"
  , "${indices.map (i => ((replaceAt passes.copy i { name = "z", seats = [9] }).fst.toList.map .name))}"
  , "${indices.map (i => twice numbers i 1)} ${indices.map (i => twice numbers i 5)}"
  , "${indices.map (i => has passes i)}"
  , "${indices.map (i => pair numbers passes i i)} ${indices.map (i => pair numbers passes i 0)}"
  , "${indices.map (i => ofMade 3 i)}"
  , "${lookups numbers indices}"
  , "${indices.map (i => (laterOfMade numbers.copy i).toList)}"
  , "${(copied numbers 5).fst.toList} ${(copied numbers 5).snd.toList}"
  , "${(copied passes { name = "z", seats = [] }).fst.toList.map .name} ${(copied passes { name = "z", seats = [] }).snd.toList.map .name}"
  , "${(numbers.copy.modify 2 (x => x + 1)).toList} ${(numbers.copy.modify 3 (x => x + 1)).toList}"
  , "${(Array.fromList ([]: List Nat)).copy.size}"
  ]
"#;

/// The answers, which are the evaluator's.
pub const EXPECTED: &str = r#"[[10, 11, 12], [12, 11, 10], [10, 11, 12], [10, 11, 12], [10, 11, 12]]
[["b", "a", "c"], ["a", "c", "b"], ["a", "b", "c"], ["a", "b", "c"], ["a", "b", "c"]]
[10, 11, 12]
["a[1, 2]", "c[3]", "none of 3", "none of 3", "none of 3"]
[[7, 11, 12, 10], [10, 11, 7, 12], [10, 11, 12], [10, 11, 12], [10, 11, 12]]
[["z", "b", "c", "a"], ["a", "b", "z", "c"], ["a", "b", "c"], ["a", "b", "c"], ["a", "b", "c"]]
[11, 13, 1, 1, 1] [50, 60, 3, 3, 3]
[True, True, False, False, False]
["10b", "12-", "--", "--", "--"] ["10b", "12b", "-b", "-b", "-b"]
[1, 2, 2, 0, 0]
[10, 11, 12, 99, 99]
[[0, 11, 12], [2, 2, 12], [3, 1, 12], [18446744073709551615, 1, 12], [100000000000000000000000, 1, 12]]
[10, 11, 12] [5, 11, 12]
["a", "b", "c"] ["z", "b", "c"]
[10, 11, 13] [10, 11, 12]
0"#;

/// A program that prints [`EXPECTED`].
pub fn program() -> String {
    format!("{LINES}\ndef main(): {{IO}} () := IO.print (Text.join lines '\\n')\n")
}

/// The same as one `test`, which the evaluator can run.
pub fn as_test() -> String {
    let expected = EXPECTED
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n");
    format!("{LINES}\ntest \"array matches\" := Text.join lines '\\n' == \"{expected}\"\n")
}
