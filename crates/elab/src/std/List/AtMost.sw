--| A counting kit: `List.AtMost holds count` says at most `count` different
--| values satisfy `holds`, without writing those values down. A search
--| whose states are lists or tuples proves its state space is small by
--| building the bound up: [`List.atMostMem`] for a listed few,
--| [`List.atMostPairs`] for pairs, [`List.atMostLists`] for lists of a fixed
--| length, [`List.atMostWeaken`] to loosen a bound or a property, and
--| [`List.atMostNonEmpty`] to carry a bound over to non-empty lists.

--| At most `count` different values satisfy `holds`: no list without
--| repeats whose items all satisfy `holds` is longer than `count`. It is
--| stated over lists, not over a `Finite` instance or a listed universe,
--| so a state type needs neither. `List.AtMost (item => item ∈ [1, 2, 3]) 3`
--| holds ([`List.atMostMemExample`]).
def List.AtMost (holds: a → Prop) (count: Nat): Prop :=
  ∀ (items: List a) => List.Distinct items → (∀ (item ∈ items) => holds item) → items.length ≤ count

--| The members of a list are at most as many as the list is long, though
--| the list may repeat: `List.AtMost (item => item ∈ xs) xs.length`.
--| For a grid's cells, `xs` is the list of cells.
theorem List.atMostMem ∀ [auto eq: DecEq a] (xs: List a): List.AtMost (item => item ∈ xs) xs.length :=
  items distinct drawn => List.distinctLength items xs distinct drawn

--| A bound on a wider property bounds a narrower one, and a larger count
--| is still a bound: `holds` implies `wider`, and `count ≤ more`.
theorem List.atMostWeaken ∀ (holds wider: a → Prop) (count more: Nat)
    (few: List.AtMost wider count) (implies: ∀ (item: a) => holds item → wider item)
    (le: count ≤ more):
    List.AtMost holds more :=
  items distinct each =>
    Nat.leTrans items.length count more (few items distinct (item member => implies item (each item member))) le

--| A list splits into what a test keeps and what it drops: the two
--| `filter`s' lengths add up to the list's.
theorem List.lengthFilterSplit ∀ (xs: List a) (p: a → Bool):
    (List.filter xs p).length + (List.filter xs (x => Bool.not (p x))).length = xs.length :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      match p x with
        | True => arithmetic [List.lengthFilterSplit rest p]
        | False => arithmetic [List.lengthFilterSplit rest p]

--| If the pairs in a list without repeats have their first components in
--| `firsts` and their second components satisfy `second`, with at most
--| `seconds` such values, the list is no longer than `firsts.length *
--| seconds`. Each first component allows at most `seconds` pairs, so the
--| pairs are counted one first component at a time.
--|
--| Proof idea: induction on `firsts`. The pairs starting with its head have
--| distinct second components, so there are at most `seconds` of them; the
--| rest start with a component of the tail.
theorem List.atMostPairsOver ∀ [auto eq: DecEq a] (second: b → Prop) (seconds: Nat)
    (fewSeconds: List.AtMost second seconds)
    (firsts: List a) (pairs: List (a, b))
    (distinct: List.Distinct pairs)
    (each: ∀ (pair ∈ pairs) => (pair.fst ∈ firsts) ∧ second pair.snd):
    pairs.length ≤ firsts.length * seconds :=
  match firsts with
    | [] =>
      match pairs with
        | [] => Nat.zeroLe 0
        | [pair, ..rest] => (each pair (Inl byComputing)).left.impossible
    | [first, ..others] =>
      let here := List.filter pairs (.fst == first)
      let elsewhere := List.filter pairs (pair => Bool.not (pair.fst == first))
      let hereSnds: List.Distinct (List.map here .snd) :=
        List.distinctMapOn (.snd) here (List.distinctFilter pairs (.fst == first) distinct) (x y inX inY same =>
          match x, y with
            | (x1, x2), (y1, y2) =>
              let sameX: x1 = first := (List.memFilterElim pairs (.fst == first) inX).right.read
              let sameY: y1 = first := (List.memFilterElim pairs (.fst == first) inY).right.read
              rewrite sameX, sameY, same)
      let hereCount: here.length ≤ seconds :=
        rewrite <- List.lengthMap here (.snd) then
          fewSeconds (List.map here .snd) hereSnds (snd member =>
            match List.memMapElim (.snd) snd here member with
              | Witness pair (Both inHere same) =>
                rewrite <- same then (each pair (List.memFilterElim pairs (.fst == first) inHere).left).right)
      let elsewhereCount: elsewhere.length ≤ others.length * seconds :=
        List.atMostPairsOver second seconds fewSeconds others elsewhere
          (List.distinctFilter pairs (pair => Bool.not (pair.fst == first)) distinct)
          (pair member =>
            let kept := List.memFilterElim pairs (pair => Bool.not (pair.fst == first)) member
            let original := each pair kept.left
            Both
              (match original.left with
                | Inl same =>
                  let dropped := kept.right
                  let atFirst: Bool.not (first == first) = True := rewrite <- same at dropped
                  let refl: Bool.not (first == first) = False := rewrite DecEq.refl first
                  Void.impossible (Bool.falseNotTrue (Eq.trans refl.flipped atFirst))
                | Inr later => later)
              original.right)
      arithmetic [List.lengthFilterSplit pairs (.fst == first)]

--| The pairs `(x, y)` with `first x` and `second y` are at most `firsts *
--| seconds` many, when at most `firsts` values satisfy `first` and at most
--| `seconds` satisfy `second`. A grid of `w` columns and `h` rows has `w * h`
--| positions.
--|
--| Proof idea: the first components of a list of such pairs, with repeats
--| dropped, satisfy `first`, so there are at most `firsts` of them; each
--| allows at most `seconds` pairs ([`List.atMostPairsOver`]).
theorem List.atMostPairs ∀ [auto eqA: DecEq a] [auto eqB: DecEq b] (first: a → Prop)
    (second: b → Prop) (firsts seconds: Nat)
    (fewFirsts: List.AtMost first firsts)
    (fewSeconds: List.AtMost second seconds):
    List.AtMost ((pair: (a, b)) => (first pair.fst) ∧ second pair.snd) (firsts * seconds) :=
  pairs distinct each =>
    let keys := List.uniqueDecEq (List.map pairs .fst)
    let keysIn: ∀ (key ∈ keys) => first key := key member =>
      match List.memMapElim (.fst) key pairs ((List.memUniqueDecEq key (List.map pairs .fst)).forward member) with
        | Witness pair (Both inPairs same) => rewrite <- same then (each pair inPairs).left
    let keysCount := fewFirsts keys (List.uniqueDecEqNoRepeats (List.map pairs .fst)) keysIn
    Nat.leTrans pairs.length
      (keys.length * seconds)
      (firsts * seconds)
      (List.atMostPairsOver second seconds fewSeconds keys pairs distinct (pair member =>
        Both
          ((List.memUniqueDecEq pair.fst (List.map pairs .fst)).backward (List.memMapIntro pairs pair member .fst))
          (each pair member).right))
      (Nat.leMulRight keys.length firsts seconds keysCount)

--| The step of [`List.atMostLists`]: lists of length `n + 1` whose items
--| satisfy `holds` are a first item and a tail, a pair, so there are at most
--| `count * Nat.pow count n` of them without repeats, given a bound for the
--| tails. `default` stands in for the first item of the empty list, which is
--| never one of them.
--|
--| Proof idea: map each list to its first item and tail. That is one to one
--| on lists of length `n + 1`, and the pairs satisfy [`List.atMostPairs`]'s
--| conditions, so the lists are no more than the pairs.
theorem List.atMostListsStep ∀ [auto eq: DecEq a] (holds: a → Prop) (count n: Nat) (default: a)
    (few: List.AtMost holds count)
    (fewTails: List.AtMost
      ((items: List a) => (items.length = n) ∧ (∀ (item ∈ items) => holds item))
      (Nat.pow count n)):
    List.AtMost
      ((items: List a) => (items.length = Succ n) ∧ (∀ (item ∈ items) => holds item))
      (count * Nat.pow count n) :=
  items distinct each =>
    let split := (list: List a) => (List.headOr list default, List.tailOf list)
    let pairs := List.map items split
    let distinctPairs: List.Distinct pairs := List.distinctMapOn split items distinct (x y inX inY same =>
      match x, y, each x inX, each y inY with
        | [], y, lengthX, lengthY => (Nat.succNotZero n lengthX.left.flipped).impossible
        | x, [], lengthX, lengthY => (Nat.succNotZero n lengthY.left.flipped).impossible
        | [x1, ..x2], [y1, ..y2], lengthX, lengthY =>
          let firstSame: x1 = y1 := Eq.cong ((pair: (a, List a)) => pair.fst) same
          let restSame: x2 = y2 := Eq.cong ((pair: (a, List a)) => pair.snd) same
          rewrite firstSame, restSame)
    let eachPair: ∀ (pair ∈ pairs) => (holds pair.fst)
      ∧ (Pair.snd pair).length = n
      ∧ ∀ (item ∈ pair.snd) => holds item :=
      pair member =>
        match List.memMapElim split pair items member with
          | Witness list (Both inItems same) =>
            match list, each list inItems with
              | [], lengthList => (Nat.succNotZero n lengthList.left.flipped).impossible
              | [first, ..rest], lengthList =>
                rewrite <- same then
                  Both
                    (lengthList.right first (Inl byComputing))
                    (Both (Nat.succInjective lengthList.left) (item member => lengthList.right item (Inr member)))
    let counted :=
      List.atMostPairs holds
        ((items: List a) => (items.length = n) ∧ (∀ (item ∈ items) => holds item))
        count
        (Nat.pow count n)
        few
        fewTails
        pairs
        distinctPairs
        eachPair
    rewrite <- List.lengthMap items split then counted

--| Lists of `length` items that each satisfy `holds` are at most `count`
--| to the power `length` many, when at most `count` values satisfy `holds`:
--| a code of 3 digits from 10 has at most `Nat.pow 10 3` values. A state
--| that is a fixed number of robots' positions is such a list.
--|
--| Proof idea: induction on `length`. The empty list is the only list of
--| length 0. A list of length `n + 1` is a first item and a tail, so lists of
--| that length map one to one to pairs of an item and a list of length `n`
--| ([`List.atMostListsStep`], which uses [`List.atMostPairs`]).
theorem List.atMostLists ∀ [auto eq: DecEq a] (holds: a → Prop) (count length: Nat)
    (few: List.AtMost holds count):
    List.AtMost
      ((items: List a) => (items.length = length) ∧ (∀ (item ∈ items) => holds item))
      (Nat.pow count length) :=
  match length with
    | 0 =>
      match
        | [], distinct, each => Nat.zeroLe 1
        | [first, ..rest], Both out others, each =>
          match rest, out, each with
            | [], out, each => Nat.leRefl 1
            | [second, ..more], out, each =>
              let firstEmpty: first = [] := List.lengthZero first (each first (Inl byComputing)).left
              let secondEmpty: second = [] := List.lengthZero second (each second (Inr (Inl byComputing))).left
              (out (Inl (Eq.trans secondEmpty firstEmpty.flipped))).impossible
    | Succ n =>
      match
        | [], distinct, each => Nat.zeroLe (Nat.pow count (Succ n))
        | [first, ..rest], distinct, each =>
          match first, each first (Inl byComputing) with
            | [], lengthFirst => (Nat.succNotZero n lengthFirst.left.flipped).impossible
            | [default, .._], lengthFirst =>
              rewrite Nat.powSucc count n then
                List.atMostListsStep holds count n default few
                  (List.atMostLists holds count n few)
                  [first, ..rest]
                  distinct
                  each

--| A bound carries over to the non-empty lists built from the values: a list
--| of distinct `NonEmptyList`s whose `toList`s satisfy `holds` is at most
--| `count` long.
--|
--| Proof idea: map each to its `toList` ([`List.distinctMap`], injective by
--| [`NonEmptyList.toListInjective`]) and apply the bound, then rewrite by
--| [`List.lengthMap`].
theorem List.atMostNonEmpty ∀ (holds: List a → Prop) (count: Nat)
    (few: List.AtMost holds count):
    List.AtMost ((xs: NonEmptyList a) => holds xs.toList) count :=
  items distinct each =>
    let mapped :=
      few
        (items.map NonEmptyList.toList)
        (List.distinctMap items distinct NonEmptyList.toList NonEmptyList.toListInjective)
        (list member =>
          let (Witness xs (Both inItems same)) := List.memMapElim NonEmptyList.toList list items member
          rewrite <- same then each xs inItems)
    rewrite <- List.lengthMap items NonEmptyList.toList then mapped

--| At most 3 values are members of `[1, 2, 3]`.
theorem List.atMostMemExample: List.AtMost (item => item ∈ [1, 2, 3]) 3 := List.atMostMem [1, 2, 3]

--| Fewer values satisfy a stricter property: every member of `[1, 2]` is a
--| member of `[1, 2, 3]`, so at most 3 values are members of `[1, 2]`.
theorem List.atMostWeakenExample: List.AtMost (item => item ∈ [1, 2]) 4 :=
  List.atMostWeaken
    (item => item ∈ [1, 2])
    (item => item ∈ [1, 2, 3])
    3
    4
    (List.atMostMem [1, 2, 3])
    (item member =>
      match member with
        | Inl same => Inl same
        | Inr (Inl same) => Inr (Inl same)
        | Inr (Inr gone) => gone.impossible)
    byComputing

--| Pairs of one of 3 numbers and one of 2 letters: at most 6.
theorem List.atMostPairsExample: List.AtMost
      ((pair: (Nat, Char)) => (pair.fst ∈ [1, 2, 3]) ∧ (pair.snd ∈ ['a', 'b']))
      (3 * 2) :=
  List.atMostPairs
    (item => item ∈ [1, 2, 3])
    (item => item ∈ ['a', 'b'])
    3
    2
    (List.atMostMem [1, 2, 3])
    (List.atMostMem ['a', 'b'])

--| Lists of 2 numbers from 1 to 3: at most 9.
theorem List.atMostListsExample: List.AtMost
      ((items: List Nat) => (items.length = 2) ∧ (items ⊆ [1, 2, 3]))
      (Nat.pow 3 2) :=
  List.atMostLists (item => item ∈ [1, 2, 3]) 3 2 (List.atMostMem [1, 2, 3])

test "List.atMostMem" := ([1, 3]: List Nat).length ≤ [1, 2, 3].length

test "List.atMostWeaken" := ([2, 1]: List Nat).length ≤ 4

test "List.atMostPairs" := List.flatMap [1, 2, 3] (x => ['a', 'b'].map (y => (x, y))) |> .length ≤ 3 * 2

test "List.atMostLists" := List.flatMap [1, 2, 3] (x => [1, 2, 3].map (y => [x, y])) |> .length ≤ Nat.pow 3 2
