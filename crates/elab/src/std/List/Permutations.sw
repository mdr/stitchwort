--| All the orders a list can be put in: `List.permutations`, with its length
--| ([`List.lengthPermutations`]) and its members ([`List.memPermutations`]).

--| Every list got by putting `x` somewhere in `xs`, from the front to the
--| back: `[1, 2].insertEverywhere 0` is `[[0, 1, 2], [1, 0, 2], [1, 2, 0]]`.
--| There is one more result than `xs` has elements
--| ([`List.lengthInsertEverywhere`]).
def List.insertEverywhere: (xs: List a) → (x: a) → List (List a)
  | [], x => [[x]]
  | [y, ..ys], x => [[x, y, ..ys], ..List.map (List.insertEverywhere ys x) (zs => [y, ..zs])]

--| Every order the elements of `xs` can be put in, each list once for each
--| way of getting it: elements are told apart by position, so a list with
--| repeats has repeated results. `[1, 2, 3].permutations` is
--| `[[1, 2, 3], [2, 1, 3], [2, 3, 1], [1, 3, 2], [3, 1, 2], [3, 2, 1]]`, and
--| `[].permutations` is `[[]]`. There are `n!` of them for `n` elements
--| ([`List.lengthPermutations`]), and they are exactly the lists that are
--| permutations of `xs` ([`List.memPermutations`]); the order of the results
--| is not part of the contract. Defined by putting the first element into
--| every place of each order of the rest.
def List.permutations (xs: List a): List (List a) :=
  xs.foldRight [[]] (x acc => List.flatMap acc (q => List.insertEverywhere q x))

test "List.permutations of three" :=
  [1, 2, 3].permutations == [[1, 2, 3], [2, 1, 3], [2, 3, 1], [1, 3, 2], [3, 1, 2], [3, 2, 1]]

test "List.permutations of nothing" := ([]: List Nat).permutations == [[]]

test "List.insertEverywhere" := [1, 2].insertEverywhere 0 == [[0, 1, 2], [1, 0, 2], [1, 2, 0]]

--| Putting an element in gives a list one longer, in every place.
theorem List.lengthInsertEverywhere ∀ (xs: List a) (x: a):
    List.length (List.insertEverywhere xs x) = Succ (List.length xs) :=
  match xs with
    | [] => byComputing
    | [y, ..ys] =>
      Eq.cong Succ
        (Eq.trans (List.lengthMap (List.insertEverywhere ys x) (zs => [y, ..zs])) (List.lengthInsertEverywhere ys x))

--| Each list got by putting `x` into `ys` is a permutation of `[x, ..ys]`.
theorem List.permInsertEverywhere ∀ (ys: List a) (x: a) (z: List a)
    (m: z ∈ List.insertEverywhere ys x):
    List.Perm z [x, ..ys] :=
  match ys, m with
    | [], Inl h => rewrite <- h then List.permRefl [x]
    | [y, ..ys], Inl h => rewrite <- h then List.permRefl [x, y, ..ys]
    | [y, ..ys], Inr h => Exists.elim (List.memMapElim (zs => [y, ..zs]) z (List.insertEverywhere ys x) h) (w both =>
      rewrite <- both.right then
        p =>
          calc List.occurrences [y, ..w] p
            _ = Bool.toNat (p y) + List.occurrences w p := List.occurrencesCons w y p
            _ = Bool.toNat (p y) + List.occurrences [x, ..ys] p :=
              Eq.cong (t => Bool.toNat (p y) + t) (List.permInsertEverywhere ys x w both.left p)
            _ = Bool.toNat (p y) + (Bool.toNat (p x) + List.occurrences ys p) :=
              Eq.cong (t => Bool.toNat (p y) + t) (List.occurrencesCons ys x p)
            _ = Bool.toNat (p x) + (Bool.toNat (p y) + List.occurrences ys p) :=
              Nat.addLeftComm (Bool.toNat (p y)) (Bool.toNat (p x)) (List.occurrences ys p)
            _ = Bool.toNat (p x) + List.occurrences [y, ..ys] p :=
              Eq.cong (t => Bool.toNat (p x) + t) (List.occurrencesCons ys y p).flipped
            _ = List.occurrences [x, y, ..ys] p := (List.occurrencesCons [y, ..ys] x p).flipped)

--| Each order of `xs` is a permutation of it.
theorem List.permPermutations ∀ (xs p: List a) (m: p ∈ List.permutations xs): List.Perm p xs := match xs, m with
  | [], Inl h => rewrite <- h then List.permRefl []
  | [x, ..xs], m =>
    List.anyElim
      (q => p ∈ List.insertEverywhere q x)
      (List.Perm p [x, ..xs])
      (List.permutations xs)
      (List.memFlatMapElim (q => List.insertEverywhere q x) p (List.permutations xs) m)
      (q inQ inserted =>
        List.permTrans p [x, ..q] [x, ..xs] (List.permInsertEverywhere q x p inserted) (r =>
          calc List.occurrences [x, ..q] r
            _ = Bool.toNat (r x) + List.occurrences q r := List.occurrencesCons q x r
            _ = Bool.toNat (r x) + List.occurrences xs r :=
              Eq.cong (t => Bool.toNat (r x) + t) (List.permPermutations xs q inQ r)
            _ = List.occurrences [x, ..xs] r := (List.occurrencesCons xs x r).flipped))

--| Every order has as many elements as the list.
theorem List.lengthOfMemPermutations ∀ (xs p: List a) (m: p ∈ List.permutations xs): List.length p = List.length xs :=
  List.permLength p xs (List.permPermutations xs p m)

--| A list of `n` elements has `n!` orders.
theorem List.lengthPermutations ∀ (xs: List a): List.length (List.permutations xs) = Nat.factorial (List.length xs) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc List.length (List.permutations [x, ..xs])
        _ = List.length (List.permutations xs) * Succ (List.length xs) :=
          List.lengthFlatMapConst
            (List.permutations xs)
            (q => List.insertEverywhere q x)
            (Succ (List.length xs))
            (q m => rewrite List.lengthInsertEverywhere q x, List.lengthOfMemPermutations xs q m)
        _ = Nat.factorial (List.length xs) * Succ (List.length xs) := rewrite List.lengthPermutations xs
        _ = Succ (List.length xs) * Nat.factorial (List.length xs) := Nat.mulComm _ _

--| The list put back in its own place among the ways of putting `x` into
--| what is left after `x` is taken out.
theorem List.memInsertEverywhereRemoveFirst ∀ [auto eq: DecEq a] (p: List a) (x: a)
    (m: x ∈ p):
    p ∈ List.insertEverywhere (p.removeFirst x) x :=
  match p, m with
    | [], m => m.impossible
    | [y, ..ys], m =>
      match DecEq.split y x with
        | Inl same =>
          rewrite DecEq.ifEq same _ _, same then
            match ys with
              | [] => Inl byComputing
              | [z, ..zs] => Inl byComputing
        | Inr apart =>
          let later: x ∈ ys := match m with
            | Inl same => (apart same).impossible
            | Inr rest => rest
          rewrite DecEq.ifNe apart _ _ then
            Inr
              (List.memMapIntro
                (List.insertEverywhere (ys.removeFirst x) x)
                ys
                (List.memInsertEverywhereRemoveFirst ys x later)
                (zs => [y, ..zs]))

--| The orders of a list are exactly the permutations of it.
theorem List.memPermutations ∀ [auto eq: DecEq a] (xs p: List a): (p ∈ List.permutations xs) ↔ List.Perm p xs := {
  forward = m => List.permPermutations xs p m,
  backward = same =>
    match xs with
      | [] =>
        match p, List.permLength p [] same with
          | [], _ => Inl byComputing
      | [x, ..xs] =>
        let inP: x ∈ p := List.memPermElim [x, ..xs] p (List.permSym p [x, ..xs] same) x (Inl byComputing)
        let rest: List.Perm (p.removeFirst x) xs :=
          List.permSym xs (p.removeFirst x) (List.permRemoveFirstOfCons x xs p (List.permSym p [x, ..xs] same))
        List.memFlatMapIntro
          (q => List.insertEverywhere q x)
          (p.removeFirst x)
          p
          (List.permutations xs)
          ((List.memPermutations xs (p.removeFirst x)).backward rest)
          (List.memInsertEverywhereRemoveFirst p x inP)
}
