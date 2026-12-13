--| Tests for `NonEmptyList`.

def NonEmptyList.example: NonEmptyList Nat := [3, 1, 4, 1, 5]

test "NonEmptyList.toList, length, singleton, cons" :=
  NonEmptyList.example.toList == [3, 1, 4, 1, 5]
    ∧ NonEmptyList.example.length == 5
    ∧ (NonEmptyList.singleton 7).toList == [7]
    ∧ (NonEmptyList.cons 1 [2, 3]).toList == [1, 2, 3]

test "NonEmptyList.count" := NonEmptyList.example.count (x => x > 2) == 3

test "NonEmptyList ==" :=
  NonEmptyList.example == { head = 3, tail = [1, 4, 1, 5] } ∧ NonEmptyList.example != NonEmptyList.singleton 3

test "NonEmptyList show" := "${NonEmptyList.example}" == "[3, 1, 4, 1, 5]"

test "NonEmptyList.reduce, foldLeft, foldRight" :=
  NonEmptyList.example.reduce Nat.add == 14
    ∧ NonEmptyList.singleton 9 |> .reduce Nat.add == 9
    ∧ ({ head = 10, tail = [3, 2] }: NonEmptyList Nat).reduce Nat.sub == 5
    ∧ NonEmptyList.example.foldLeft 0 Nat.add == 14
    ∧ ({ head = 1, tail = [2, 3] }: NonEmptyList Nat).foldRight 0 (x acc => acc * 10 + x) == 321

test "NonEmptyList.last, init" :=
  NonEmptyList.example.last == 5
    ∧ (NonEmptyList.singleton 2).last == 2
    ∧ NonEmptyList.example.init == [3, 1, 4, 1]
    ∧ (NonEmptyList.singleton 2).init == []

test "NonEmptyList.get, getOr" :=
  NonEmptyList.example.get 2 == Some 4
    ∧ NonEmptyList.example.get 5 == None
    ∧ NonEmptyList.example.getOr 2 0 == 4
    ∧ NonEmptyList.example.getOr 9 0 == 0

test "NonEmptyList.maximum, minimum" :=
  NonEmptyList.example.maximum == 5 ∧ NonEmptyList.example.minimum == 1 ∧ (NonEmptyList.singleton 0).maximum == 0

test "NonEmptyList.maxBy, minBy: the first wins a tie" :=
  ({ head = (1, "a"), tail = [(3, "b"), (3, "c"), (0, "d"), (0, "e")] }: NonEmptyList (Pair Nat Text)).maxBy Pair.fst
    == (3, "b")
    ∧ ({ head = (1, "a"), tail = [(3, "b"), (3, "c"), (0, "d"), (0, "e")] }: NonEmptyList (Pair Nat Text)).minBy
        Pair.fst
      == (0, "d")

test "NonEmptyList.maximumOf, minimumOf" :=
  NonEmptyList.example.maximumOf (x => x * 2) == 10 ∧ NonEmptyList.example.minimumOf (x => 10 - x) == 5

test "NonEmptyList.minMaxOf" :=
  NonEmptyList.example.minMaxOf (x => x * 2)
    == MkPair (NonEmptyList.example.minimumOf (x => x * 2)) (NonEmptyList.example.maximumOf (x => x * 2))
    ∧ ({ head = 4, tail = [9, 2, 9, 2] }: NonEmptyList Nat).minMaxOf (x => x) == MkPair 2 9
    ∧ ({ head = 4, tail = [] }: NonEmptyList Nat).minMaxOf (x => x) == MkPair 4 4
    ∧ ({ head = 3, tail = [1] }: NonEmptyList Nat).minMaxOf (x => 10 - x) == MkPair 7 9

test "NonEmptyList.map, zip, zipWith" :=
  (NonEmptyList.example.map (x => x + 1)).toList == [4, 2, 5, 2, 6]
    ∧ (NonEmptyList.example.zip { head = "a", tail = ["b"] }).toList == [(3, "a"), (1, "b")]
    ∧ (NonEmptyList.example.zipWith NonEmptyList.example Nat.add).toList == [6, 2, 8, 2, 10]

test "NonEmptyList.flatMap" := NonEmptyList.example.flatMap (x => [x, x * 10]) == [3, 30, 1, 10, 4, 40, 1, 10, 5, 50]

test "NonEmptyList.sumBy" := NonEmptyList.example.sumBy (x => x * 2) == 28

test "NonEmptyList.sum, product" := NonEmptyList.example.sum == 14 ∧ NonEmptyList.example.product == 60

test "NonEmptyList.filter, filterMap, take, drop" :=
  NonEmptyList.example.filter (x => x > 2) == [3, 4, 5]
    ∧ NonEmptyList.example.filter (x => x > 9) == []
    ∧ NonEmptyList.example.filterMap (x => if x > 3 then Some (x * 2) else None) == [8, 10]
    ∧ NonEmptyList.example.take 2 == [3, 1]
    ∧ NonEmptyList.example.take 0 == []
    ∧ NonEmptyList.example.drop 3 == [1, 5]
    ∧ NonEmptyList.example.drop 9 == []

test "NonEmptyList.dedupAdjacent" :=
  ({ head = 1, tail = [1, 2, 2, 1] }: NonEmptyList Nat).dedupAdjacent.toList == [1, 2, 1]
    ∧ (NonEmptyList.singleton 4).dedupAdjacent.toList == [4]

test "NonEmptyList.withIndex, mapWithIndex" :=
  NonEmptyList.example.withIndex.toList.map (.fst) == [0, 1, 2, 3, 4]
    ∧ NonEmptyList.example.mapWithIndex (i x => i * x) |> .toList == [0, 1, 8, 3, 20]

test "NonEmptyList.toSet" := NonEmptyList.example.toSet.toList == [1, 3, 4, 5]

test "NonEmptyList.findMap" :=
  NonEmptyList.example.findMap (x => if x > 3 then Some (x * 2) else None) == Some 8
    ∧ NonEmptyList.example.findMap (x => if x > 9 then Some x else None) == None

test "NonEmptyList.find, findIndex, indexOf" :=
  NonEmptyList.example.find (x => x > 3) == Some 4
    ∧ NonEmptyList.example.find (x => x > 9) == None
    ∧ NonEmptyList.example.findIndex (x => x > 3) == Some 2
    ∧ NonEmptyList.example.indexOf 1 == 1
    ∧ NonEmptyList.example.indexOf 9 == 5

test "NonEmptyList.partition, takeWhile, dropWhile, span" :=
  NonEmptyList.example.partition (x => x > 2) == MkPair [3, 4, 5] [1, 1]
    ∧ NonEmptyList.example.takeWhile (x => x > 2) == [3]
    ∧ NonEmptyList.example.dropWhile (x => x > 2) == [1, 4, 1, 5]
    ∧ NonEmptyList.example.span (x => x < 4) == MkPair [3, 1] [4, 1, 5]
    ∧ NonEmptyList.example.takeWhile (x => x > 9) == []

test "NonEmptyList.splitAt, takeRight, dropRight" :=
  NonEmptyList.example.splitAt 2 == MkPair [3, 1] [4, 1, 5]
    ∧ NonEmptyList.example.takeRight 2 == [1, 5]
    ∧ NonEmptyList.example.dropRight 2 == [3, 1, 4]

test "NonEmptyList.join, joinWith" :=
  ({ head = "a", tail = ["b", "c"] }: NonEmptyList Text).join ',' == "a,b,c"
    ∧ ({ head = "a", tail = ["b", "c"] }: NonEmptyList Text).joinWith ", " == "a, b, c"
    ∧ (NonEmptyList.singleton "a").joinWith ", " == "a"

test "NonEmptyList.reverse" :=
  NonEmptyList.example.reverse.toList == [5, 1, 4, 1, 3] ∧ (NonEmptyList.singleton 1).reverse.toList == [1]

test "NonEmptyList.append, appendList, prependList" :=
  (NonEmptyList.example.append (NonEmptyList.singleton 9)).toList == [3, 1, 4, 1, 5, 9]
    ∧ (NonEmptyList.singleton 1 |> .appendList []).toList == [1]
    ∧ (NonEmptyList.singleton 1 |> .appendList [2]).toList == [1, 2]
    ∧ (NonEmptyList.prependList [7, 8] (NonEmptyList.singleton 1)).toList == [7, 8, 1]
    ∧ (NonEmptyList.prependList [] (NonEmptyList.singleton 1)).toList == [1]

test "NonEmptyList.sort, sortBy: stable" :=
  NonEmptyList.example.sort.toList == [1, 1, 3, 4, 5]
    ∧ (NonEmptyList.example.sortBy (x y => Nat.compare y x)).toList == [5, 4, 3, 1, 1]
    ∧ (({ head = (2, "a"), tail = [(1, "b"), (2, "c"), (1, "d")] }: NonEmptyList (Pair Nat Text)).sortBy (x y =>
      Nat.compare x.fst y.fst)).toList
      == [(1, "b"), (1, "d"), (2, "a"), (2, "c")]

test "NonEmptyList.contains, any, all" :=
  NonEmptyList.example.contains 4
    ∧ !NonEmptyList.example.contains 9
    ∧ NonEmptyList.example.any (x => x > 4)
    ∧ !NonEmptyList.example.any (x => x > 5)
    ∧ NonEmptyList.example.all (x => x > 0)
    ∧ !NonEmptyList.example.all (x => x > 1)

test "List.toNonEmpty, List.nonEmpty" :=
  ([1, 2, 3].toNonEmpty).toList == [1, 2, 3]
    ∧ ([1, 2, 3].nonEmpty == Some { head = 1, tail = [2, 3] })
    ∧ (([]: List Nat).nonEmpty == None)

test "NonEmptyList.flatten" :=
  let xss: NonEmptyList (NonEmptyList Nat) := { head = { head = 1, tail = [2] }, tail = [{ head = 3, tail = [] }] }
  xss.flatten.toList == [1, 2, 3]

test "NonEmptyList.replace" :=
  let digits := (head: Nat) (tail: List Nat) => ({ head, tail }: NonEmptyList Nat)
  (digits 1 [0, 1]).replace (digits 1 []) (digits 8 []) |> .toList == [8, 0, 8]

test "NonEmptyList.reverseTimeIs" :=
  NonEmptyList.reverse.time { head = 7, tail = [] } == 4 ∧ NonEmptyList.reverse.time { head = 4, tail = [5, 6] } == 10

test "NonEmptyList.only" :=
  (NonEmptyList.singleton 7).only == Some 7 ∧ NonEmptyList.example.only == None ∧ (NonEmptyList.cons 1 [2]).only == None

test "NonEmptyList.concat, startsWith, chunksOf, windows, init" :=
  let xs: NonEmptyList Nat := { head = 1, tail = [2, 3, 4, 5] }
  let lists: NonEmptyList (List Nat) := { head = [1], tail = [[], [2, 3]] }
  lists.concat == [1, 2, 3]
    ∧ xs.startsWith [1, 2]
    ∧ !xs.startsWith [2]
    ∧ xs.chunksOf 2 == [[1, 2], [3, 4], [5]]
    ∧ xs.windows 4 == [[1, 2, 3, 4], [2, 3, 4, 5]]
    ∧ xs.init == [1, 2, 3, 4]
