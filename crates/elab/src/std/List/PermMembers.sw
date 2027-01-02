--| Lemmas about `List.Perm` and the members of lists without repeats: a
--| permutation has the same elements ([`List.memPermElim`]), two lists without
--| repeats and with the same members are permutations of each other
--| ([`List.permOfSameMembers`]), and `List.NumberWith`, the number of values
--| a test is true of. Also counting a test apart from one value
--| ([`List.occurrencesSplit`]), with the `Nat.addSwap` it uses, and counting
--| over the members of a list ([`List.countLeMem`]). They are here and not in
--| `List/Count.sw` because `Nat.addSwap` is proved by `algebra` and `∈` needs
--| `List/Membership.sw`, and a program that counts shouldn't load either.

--| Permutations have the same elements.
theorem List.memPermElim ∀ [auto eq: DecEq a] (xs ys: List a) (h: List.Perm xs ys) (x: a) (m: x ∈ xs): x ∈ ys :=
  let inXs: xs.any (y => y == x) := Witness x (Both m (DecEq.refl x))
  let found: ys.any (y => y == x) := Eq.trans (Eq.flipped (List.anyPerm xs ys h (y => y == x))) inXs
  let Witness y (Both inYs e) := found
  rewrite <- e.read then inYs

--| Two permutations have the same elements: [`List.memPermElim`] both ways.
theorem List.memPerm ∀ [auto eq: DecEq a] [xs ys: List a] [x: a] (h: List.Perm xs ys): x ∈ xs ↔ x ∈ ys := {
  forward = member => List.memPermElim xs ys h x member,
  backward = member => List.memPermElim ys xs (List.permSym xs ys h) x member
}

--| Counting with a test that passes wherever another does, on the list's
--| elements, counts at least as many.
theorem List.countLeMem ∀ (xs: List a) (p q: a → Bool)
    (weaker: ∀ (x: a) (m: x ∈ xs) => p x = True → q x = True):
    List.count xs p ≤ List.count xs q :=
  match xs with
    | [] => Nat.leRefl 0
    | [x, ..rest] =>
      let below := List.countLeMem rest p q (y m => weaker y (Inr m))
      rewrite List.countCons rest x p, List.countCons rest x q then
        match passes: p x with
          | True => rewrite weaker x (Inl byComputing) passes then below
          | False => Nat.leTrans _ _ _ below (Nat.leAddLeft (Bool.toNat (q x)) (List.count rest q))

--| Counting with a test that passes wherever another does counts strictly more when some element passes it but not the other.
theorem List.countLtMem: ∀ (xs: List a) (p q: a → Bool) => (∀ (x: a) (m: x ∈ xs) => p x = True → q x = True)
      → ∀ (y ∈ xs) => q y = True → p y = False → List.count xs p < List.count xs q
  | [], p, q, weaker, y, none, passes, fails => none.impossible
  | [x, ..rest], p, q, weaker, y, Inl same, passes, fails =>
    rewrite List.countCons rest x p, List.countCons rest x q, same, passes, fails then
      List.countLeMem rest p q (z m => weaker z (Inr m))
  | [x, ..rest], p, q, weaker, y, Inr later, passes, fails =>
    let below := List.countLtMem rest p q (z m => weaker z (Inr m)) y later passes fails
    rewrite List.countCons rest x p, List.countCons rest x q then
      match kept: p x with
        | True => rewrite weaker x (Inl byComputing) kept then below
        | False => Nat.leTrans _ _ _ below (Nat.leAddLeft (Bool.toNat (q x)) (List.count rest q))

--| Rearranging the four terms of two sums.
theorem Nat.addSwap ∀ (a b c d: Nat): (a + b) + (c + d) = (a + c) + (b + d) := algebra

--| Counting `p`, apart from `v` and at `v`.
theorem List.occurrencesSplit ∀ [auto eq: DecEq a] (xs: List a) (v: a) (p: a → Bool):
    List.occurrences xs p = List.occurrences xs (x => p x ∧ ¬(x == v)) + List.occurrences xs (x => p x ∧ (x == v)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      let one: Bool.toNat (p x) = Bool.toNat (p x ∧ ¬(x == v)) + Bool.toNat (p x ∧ (x == v)) := match p x, x == v with
        | True | False, True | False => byComputing
      calc List.occurrences [x, ..xs] p
        _ = Bool.toNat (p x) + List.occurrences xs p := List.occurrencesCons xs x p
        _ = (Bool.toNat (p x ∧ ¬(x == v)) + Bool.toNat (p x ∧ (x == v))) + List.occurrences xs p :=
          Eq.cong (t => t + List.occurrences xs p) one
        _ = (Bool.toNat (p x ∧ ¬(x == v)) + Bool.toNat (p x ∧ (x == v)))
            + (List.occurrences xs (y => p y ∧ ¬(y == v)) + List.occurrences xs (y => p y ∧ (y == v))) :=
          Eq.cong (t => (Bool.toNat (p x ∧ ¬(x == v)) + Bool.toNat (p x ∧ (x == v))) + t) (List.occurrencesSplit xs v p)
        _ = (Bool.toNat (p x ∧ ¬(x == v)) + List.occurrences xs (y => p y ∧ ¬(y == v)))
            + (Bool.toNat (p x ∧ (x == v)) + List.occurrences xs (y => p y ∧ (y == v))) :=
          Nat.addSwap
            (Bool.toNat (p x ∧ ¬(x == v)))
            (Bool.toNat (p x ∧ (x == v)))
            (List.occurrences xs (y => p y ∧ ¬(y == v)))
            (List.occurrences xs (y => p y ∧ (y == v)))
        _ = List.occurrences [x, ..xs] (y => p y ∧ ¬(y == v)) + List.occurrences [x, ..xs] (y => p y ∧ (y == v)) :=
          rewrite List.occurrencesCons xs x (y => p y ∧ ¬(y == v)), List.occurrencesCons xs x (y => p y ∧ (y == v))

--| Counting at `x` in a list without `x` finds nothing.
theorem List.occurrencesAbsent ∀ [auto eq: DecEq a] (xs: List a) (x: a) (p: a → Bool)
    (n: x ∉ xs):
    List.occurrences xs (y => p y ∧ (y == x)) = 0 :=
  match xs with
    | [] => byComputing
    | [y, ..ys] =>
      match e: y == x with
        | True => Void.impossible (n (Inl e.read))
        | False => rewrite Bool.andFalse (p y), List.occurrencesAbsent ys x p (m => n (Inr m))

--| Counting at `x` in a list with `x` once finds `x` if it passes `p`.
theorem List.occurrencesOnce ∀ [auto eq: DecEq a] (xs: List a) (x: a) (p: a → Bool)
    (h: List.Distinct xs)
    (h1: x ∈ xs):
    List.occurrences xs (y => p y ∧ (y == x)) = Bool.toNat (p x) :=
  match xs, h, h1 with
    | [], d, m => m.impossible
    | [y, ..ys], Both notMem d, Inl e =>
      rewrite List.occurrencesCons ys y (z => p z ∧ (z == x)),
          e,
          DecEq.refl x,
          Bool.andTrue (p x),
          List.occurrencesAbsent ys x p (rewrite e at notMem) then
        Nat.addZero (Bool.toNat (p x))
    | [y, ..ys], Both notMem d, Inr m =>
      match e: y == x with
        | True => Void.impossible (notMem (rewrite e.read then m))
        | False => rewrite Bool.andFalse (p y), List.occurrencesOnce ys x p d m

--| Two lists without repeats and with the same members are the same elements
--| in another order.
theorem List.permOfSameMembers ∀ [auto eq: DecEq a] (xs ys: List a)
    (dx: List.Distinct xs)
    (dy: List.Distinct ys)
    (there: xs ⊆ ys)
    (back: ys ⊆ xs):
    List.Perm xs ys :=
  match xs, ys, dx with
    | [], [], dx => p => byComputing
    | [], [y, ..ys], dx => p => Void.impossible (back y (Inl byComputing))
    | [x, ..xs], ys, Both notMem dx => p =>
      let others := List.filter ys (z => ¬(z == x))
      let rest: List.occurrences xs p = List.occurrences others p :=
        List.permOfSameMembers xs others dx
          (List.distinctFilter ys (z => ¬(z == x)) dy)
          (z m =>
            List.memFilterIntro ys
              (z => ¬(z == x))
              (there z (Inr m))
              (match e: z == x with
                | True => Void.impossible (notMem (rewrite <- e.read then m))
                | False => byComputing))
          (z m =>
            match List.memFilterElim ys (z => ¬(z == x)) m with
              | Both inYs notX =>
                match back z inYs with
                  | Inl e => Void.impossible (Bool.falseNotTrue (rewrite e, DecEq.refl z at notX))
                  | Inr inXs => inXs)
          p
      rewrite List.occurrencesSplit ys x p,
          List.occurrencesOnce ys x p dy (there x (Inl byComputing)),
          <- List.occurrencesFilter ys (z => ¬(z == x)) p,
          <- rest,
          List.occurrencesCons xs x p then
        Nat.addComm (Bool.toNat (p x)) (List.occurrences xs p)

--| `n` is the number of values `x` with `p x`: some list without repeats has
--| exactly those values, and `n` elements. For a `p` true of finitely many
--| values, where a `Set` isn't at hand: the points where two lines cross,
--| say. Any two such lists have the same length ([`List.numberWithUnique`]),
--| so it says what the number is.
def List.NumberWith (n: Nat) (p: a → Bool): Prop :=
  Exists (List a) (xs => List.Distinct xs ∧ (∀ (x: a) => (x ∈ xs ↔ p x = True)) ∧ List.length xs = n)

--| The number of values with `p` is one number.
theorem List.numberWithUnique ∀ [auto eq: DecEq a] (p: a → Bool) (n m: Nat)
    (first: List.NumberWith n p)
    (second: List.NumberWith m p):
    n = m :=
  match first, second with
    | Witness xs (Both dx (Both memX lengthX)), Witness ys (Both dy (Both memY lengthY)) =>
      let same := List.permOfSameMembers xs ys dx dy (x inX => (memY x).backward ((memX x).forward inX)) (y inY =>
        (memX y).backward ((memY y).forward inY))
      rewrite <- lengthX, <- lengthY then List.permLength xs ys same

--| Two tests that agree everywhere are true of the same number of values.
theorem List.numberWithCong ∀ (n: Nat) (p q: a → Bool)
    (same: ∀ (x: a) => p x = q x)
    (counted: List.NumberWith n p):
    List.NumberWith n q :=
  match counted with
    | Witness xs (Both distinct (Both members length)) =>
      Witness xs (Both distinct (Both (x => rewrite <- same x then members x) length))
