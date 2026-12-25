-- Conditions whose element or container performs something, recursion through a membership, and local definitions.
import Std (Bag, Fail, BiMap, Bool, Eq, IO, List, Map, Nat, NonEmptyList, Option, Pair, Set, Text)
ability Log where
  say: Nat → {Log} ()
ability Fetch where
  ask: Nat → {Fetch} Set Nat
def quiet (prog: () → {Log | e} a): {e} a :=
  handle prog() with
    | return x => x
    | say n, k => k()
def count (prog: () → {Log | e} a): {e} Pair Nat a :=
  handle prog() with
    | return x => (0, x)
    | say n, k =>
      let rest := k()
      (rest.fst + 1, rest.snd)
def loud (n: Nat): {Log} Nat :=
  say n
  n
def loudSet (xs: List Nat): {Log} Set Nat :=
  say 100
  xs.toSet
def loudList (xs: List Nat): {Log} List Nat :=
  say 100
  xs
def ifElem(): {Log} Nat := if loud 2 ∈ [1, 2].toSet then 1 else 2
def ifCont(): {Log} Nat := if 2 ∈ loudSet [1, 2] then 1 else 2
def ifBoth(): {Log} Nat := if loud 2 ∈ loudSet [1, 2] then 1 else 2
def ifNot(): {Log} Nat := if loud 2 ∉ loudSet [1, 2] then 1 else 2
def ifListE(): {Log} Nat := if loud 2 ∈ loudList [1, 2] then 1 else 2
def ifRange(): {Log} Nat := if loud 4 ∈ 3 ..< 9 then 1 else 2
def ifRangeEnd(): {Log} Nat := if 4 ∈ 3 ..< loud 9 then 1 else 2
def ifRangeN(): {Log} Nat := if loud 4 ∉ 3 ..< loud 9 then 1 else 2
def ifAnd(): {Log} Nat := if loud 2 ∈ loudSet [1, 2] && loud 3 ∈ loudSet [3] then 1 else 2
def ifOr(): {Log} Nat := if loud 2 ∈ loudSet [1, 2] || loud 3 ∈ loudSet [3] then 1 else 2
def ifAndR (s: Set Nat): {Log} Nat := if 2 ∈ s && loud 3 == 3 then 1 else 2
def ifOrR (s: Set Nat): {Log} Bool := 2 ∉ s || loud 3 == 3
def ifAndB (s: Set Nat): {Log} Bool := 2 ∈ s && loud 3 ∈ s
def grp (s: Set Nat): {Log} Bool := (2 ∈ s && 3 ∈ s) && loud 3 ∈ s
def branches (s: Set Nat): {Log} Nat := if 2 ∈ s then loud 5 else 2
def branches2 (s: Set Nat): {Log} () := if 2 ∈ s then say 5 else ()
def onlyThen (s: Set Nat): {Log} () :=
  if 2 ∈ s then say 5
  say 6
def filt (xs ys: List Nat): List Nat := xs.filter (x => x ∈ ys.map (y => y + 1) && x != 3)
def filt2 (xs ys: List Nat): List Nat := xs.map (x => if x ∈ ys.map (y => y + 1) then x else 0)
def filt3 (xs ys: List Nat): List Nat := xs.map (x => if x ∉ ys.filter (y => y ∈ xs) then x else 0)
def poly (f: Nat → {e} Set Nat): {e} Nat := if 1 ∈ f 2 then 1 else 2
def polyB (f: Nat → {e} Set Nat): {e} Bool := 1 ∈ f 2 && 3 ∉ f 4
def polyBr (s: Set Nat) (f: Nat → {e} Nat): {e} Nat := if 1 ∈ s then f 1 else f 2
def polyRight (s: Set Nat) (f: Nat → {e} Bool): {e} Bool := 1 ∈ s && f 2
def polyRight2 (s: List Nat) (f: Nat → {e} Bool): {e} Bool := 1 ∉ s || f 2
def fails (n: Nat) (s: Set Nat): {Fail} Nat := if n ∈ s then n else Fail.fail "no"
def failsG (n: Nat) (s: List Nat): {Fail} Nat :=
  if n ∉ s then Fail.fail "no"
  n
def partial (n: Nat) (s: Set Nat): {Partial} Nat := if n ∈ s then partial (n + 1) s else n
def loop (fuel n: Nat) (s: Set Nat): Nat := match fuel with
  | 0 => n
  | Succ f => if n ∈ s then loop f (n + 1) s else n
def loopL (fuel n: Nat) (s: List Nat): Nat := match fuel with
  | 0 => n
  | Succ f if n ∈ s => loopL f (n + 1) s
  | _ => n
def dedup (xs seen: List Nat): List Nat := match xs with
  | [] => []
  | [x, ..rest] => if x ∈ seen then dedup rest seen else [x, ..dedup rest [x, ..seen]]
def dedupS (xs: List Nat) (seen: Set Nat): List Nat := match xs with
  | [] => []
  | [x, ..rest] if x ∈ seen => dedupS rest seen
  | [x, ..rest] => [x, ..dedupS rest (seen.insert x)]
def rec (n lim: Nat): Nat
    decreasing lim - n
:=
  if n ∈ 0 ..< lim then rec (n + 1) lim else n
def recA (n lim: Nat): Nat
    decreasing lim - n
:=
  if n < lim then recA (n + 1) lim else n
def allIn (xs ys: List Nat): Bool := match xs with
  | [] => True
  | [x, ..rest] => x ∈ ys && allIn rest ys
def anyIn (xs ys: List Nat): Bool := match xs with
  | [] => False
  | [x, ..rest] => x ∈ ys || anyIn rest ys
def allSet (xs: List Nat) (ys: Set Nat): Bool := match xs with
  | [] => True
  | [x, ..rest] => (x ∈ ys && x != 0) && allSet rest ys
def localDef (xs: List Nat): Nat :=
  def near (n: Nat): List Nat := [n, n + 1]
  if 3 ∈ near 2 then 1 else 2
def localDef2 (xs: List Nat): Nat :=
  def near (n: Nat): List Nat := match n with
    | 0 => []
    | Succ k => [k, ..near k]
  if 3 ∈ near 2 && 4 ∉ near 5 then 1 else 2
def localIn (s: Set Nat): Nat :=
  def go (xs: List Nat): Nat := match xs with
    | [] => 0
    | [x, ..r] => if x ∈ s then go r + 1 else go r
  go [1, 2]
test "elem" := count ifElem == (1, 1)
test "cont" := count ifCont == (1, 1)
test "both" := count ifBoth == (2, 1)
test "not" := count ifNot == (2, 2)
test "list" := count ifListE == (2, 1)
test "range" := count ifRange == (1, 1)
test "rangeEnd" := count ifRangeEnd == (1, 1)
test "rangeN" := count ifRangeN == (2, 2)
test "and" := count ifAnd == (4, 1)
test "or" := count ifOr == (2, 1)
test "in" := 3 ∈ [1, 2, 3]
test "inSet" := 3 ∉ [1, 2].toSet
test "both sides" := 3 ∈ [1, 3] && 4 ∉ [1, 2].toSet
test "dedup" := dedup [1, 2, 1] [] == dedupS [1, 2, 1] Set.empty
theorem ifCount: count ifBoth = (2, 1) := byComputing
