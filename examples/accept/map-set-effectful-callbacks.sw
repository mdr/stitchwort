-- `Map`'s and `Set`'s own map, filter, folds, any, all, count and sumBy take
-- callbacks that may perform abilities, with `List`'s promises (SW-7239,
-- D4106, docs/proposals/map-set-effectful-callbacks.md): effects run in key
-- order (foldRight's, largest key first), each entry's callback is called at
-- most once, and any and all stop once the answer is decided.
import Std (List, Fail, Map, Set)

ability Log where
  say: Nat → {Log} ()

-- Runs a computation that logs, collecting what it said, in order.
def Log.collect (program: () → {Log} a): Pair a (List Nat) :=
  handle program() with
    | return result => MkPair result []
    | Log.say n, k =>
      let rest := k ()
      MkPair rest.fst [n, ..rest.snd]

def scores: Map Nat Nat := Map.fromList [(3, 30), (1, 10), (2, 20)]
def keys: Set Nat := Set.fromList [3, 1, 2]

def below (limit n: Nat): {Fail} Nat := if n < limit then n else Fail.fail "${n} is too big"

-- Pure callbacks are the plain functions.
test "pure map" := (scores.map (n => n + 1)).toList == [(1, 11), (2, 21), (3, 31)]
test "pure filter" := (scores.filter (key n => key > 1)).toList == [(2, 20), (3, 30)]
test "pure partition" := (keys.partition (n => n > 1)).fst.toList == [2, 3]
test "pure count" := keys.count (n => n > 1) == 2

-- A failing callback gives its message: the first bad entry in key order.
test "map fails at the first bad value" := Fail.toResult (() => (scores.map (below 25)).size) == Err "30 is too big"
test "mapWithKey fails at the first bad value" :=
  Fail.toResult (() => (scores.mapWithKey (key n => below 15 n)).size) == Err "20 is too big"
test "filter fails" := Fail.toResult (() => (scores.filter (key n => below 15 n > 0)).size) == Err "20 is too big"
test "filterMap fails" :=
  Fail.toResult (() => (scores.filterMap (key n => Some (below 15 n))).size) == Err "20 is too big"
test "partition fails" :=
  Fail.toResult (() => (scores.partition (key n => below 15 n > 0)).fst.size) == Err "20 is too big"
test "foldLeft fails at the smallest bad key" :=
  Fail.toResult (() => scores.foldLeft 0 (acc key n => acc + below 2 key + below 40 n)) == Err "2 is too big"
test "foldRight fails at the largest bad key" :=
  Fail.toResult (() => scores.foldRight 0 (key n acc => acc + below 2 key)) == Err "3 is too big"
test "count fails" := Fail.toResult (() => scores.count (key n => below 25 n > 0)) == Err "30 is too big"
test "sumBy fails" := Fail.toResult (() => scores.sumBy (key n => below 25 n)) == Err "30 is too big"
test "set map fails" := Fail.toResult (() => (keys.map (below 3)).size) == Err "3 is too big"
test "set filter fails" := Fail.toResult (() => (keys.filter (n => below 3 n > 0)).size) == Err "3 is too big"
test "set fold fails" := Fail.toResult (() => keys.foldLeft 0 (acc n => acc + below 3 n)) == Err "3 is too big"

-- any and all stop once decided: key 3's callback would fail.
test "any stops at the first match" :=
  Fail.toResult (() => scores.any (key n => if key == 2 then True else below 25 n > 100)) == Ok True
test "all stops at the first miss" :=
  Fail.toResult (() => scores.all (key n => if key == 2 then False else below 25 n > 5)) == Ok False
test "set any stops" := Fail.toResult (() => keys.any (n => if n == 2 then True else below 3 n > 100)) == Ok True
test "set all stops" := Fail.toResult (() => keys.all (n => if n == 2 then False else below 3 n > 0)) == Ok False

-- The callback is called once per entry, in key order, and the results are right.
test "map logs in key order, once each" :=
  Log.collect (() => (scores.map (n => (Log.say n; n + 1))).toList) == MkPair [(1, 11), (2, 21), (3, 31)] [10, 20, 30]
test "foldRight logs largest key first" :=
  Log.collect (() => scores.foldRight 0 (key n acc => (Log.say key; acc + n))) == MkPair 60 [3, 2, 1]
test "partition calls the predicate once per key" :=
  Log.collect (() => (keys.partition (n => (Log.say n; n > 1))).fst.toList) == MkPair [2, 3] [1, 2, 3]
test "any logs up to the match" :=
  Log.collect (() => scores.any (key n => (Log.say key; key == 2))) == MkPair True [1, 2]
test "count and sumBy" :=
  Log.collect (() => keys.count (n => (Log.say n; n != 2))) == MkPair 2 [1, 2, 3]
    ∧ Log.collect (() => keys.sumBy (n => (Log.say n; n * 2))) == MkPair 12 [1, 2, 3]
