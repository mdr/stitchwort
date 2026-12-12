--| `Numbering v`: a one-to-one numbering of some values of `v` by `0 ..< size`.
--| Data about the numbered values can live in an array of `size` slots, which
--| is what [`Graph.distances`] does with `(numbering := grid.numbering)`, and
--| what a constraint solver does for its variables.
--|
--| Build one with [`Numbering.ofList`] (the values of a list, in order), [`Numbering.ofSet`] (a set's, in set order),
--| [`Numbering.none`] (no values) or, for a grid's positions, `Grid.numbering`.

--| A one-to-one numbering of some values of `v` by `0 ..< size`: each numbered
--| value has its own number, and `decode` turns a number back into its value.
--| Values without a number are allowed (`number` gives `None`), so a numbering
--| can cover part of a type, such as the positions on a grid. Data about the
--| numbered values can live in an array of `size` slots. The proofs are erased
--| at run time, so a numbering is its size and two functions.
type Numbering (v: Type) = {
  size: Nat,
  number: v → Option Nat,
  decode: Nat → Option v,
  --| Every number is below `size`.
  below: ∀ (value: v) (i: Nat) => number value = Some i → i < size,
  --| Decoding a value's number gives the value back.
  roundTrip: ∀ (value: v) (i: Nat) => number value = Some i → decode i = Some value,
  --| Every number below `size` is some value's.
  onto: ∀ (i: Nat) => i < size → ∃ (value: v) => number value = Some i
}

--| The numbering of no values, with size 0: [`Graph.distances`] with it keeps
--| its costs in maps.
def Numbering.none: Numbering v := {
  size = 0,
  number = _ => None,
  decode = _ => None,
  below = value i numbered => (Option.noneNotSome i numbered).impossible,
  roundTrip = value i numbered => (Option.noneNotSome i numbered).impossible,
  onto = i small => Void.impossible (arithmetic)
}

--| Two values with the same number are the same value.
theorem Numbering.distinct ∀ (numbering: Numbering v) [a b: v] [i: Nat]
    (numberA: numbering.number a = Some i)
    (numberB: numbering.number b = Some i):
    a = b :=
  Option.someInjective (Eq.trans (numbering.roundTrip a i numberA).flipped (numbering.roundTrip b i numberB))

-- Numbering a list

--| A list without repeats has each element at one position.
theorem List.distinctGetInjective ∀ (xs: List a)
    (d: List.Distinct xs)
    (i j: Nat) (x: a)
    (atI: List.get xs i = Some x)
    (atJ: List.get xs j = Some x):
    i = j :=
  match xs, d, i, j with
    | [y, ..ys], _, Zero, Zero => byComputing
    | [y, ..ys], d, Zero, Succ j =>
      let same: y = x := Option.someInjective atI
      Void.impossible (d.left (rewrite same then List.memOfGet ys j x atJ))
    | [y, ..ys], d, Succ i, Zero =>
      let same: y = x := Option.someInjective atJ
      Void.impossible (d.left (rewrite same then List.memOfGet ys i x atI))
    | [y, ..ys], d, Succ i, Succ j => Eq.cong Succ (List.distinctGetInjective ys d.right i j x atI atJ)

--| `variable`'s number in `numbers`, if `names` has it back at that number.
def Numbering.numberIn [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat) (variable: v): Option Nat :=
  (numbers.get variable).flatMap (number =>
    (names.get number).flatMap (name => if name == variable then Some number else None))

--| A number `numberIn` gives decodes to the value: [`Numbering.ofList`]'s `roundTrip`.
theorem Numbering.numberInRoundTrip ∀ [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat)
    (variable: v) (number: Nat)
    (numbered: Numbering.numberIn names numbers variable = Some number):
    names.get number = Some variable :=
  match got: numbers.get variable with
    | Some first =>
      match at: names.get first with
        | Some name =>
          match same: name == variable with
            | True =>
              let one: first = number := Option.someInjective numbered
              rewrite <- one, at, DecEq.sound same

--| A number `numberIn` gives is below the array's size: [`Numbering.ofList`]'s `below`.
theorem Numbering.numberInBelow ∀ [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat) (variable: v) (number: Nat)
    (numbered: Numbering.numberIn names numbers variable = Some number):
    number < names.size :=
  if lt: number < names.size then lt
  else
    let past := Array.getPast names number (Nat.leOfNotLt number names.size lt)
    Void.impossible
      (Option.noneNotSome variable
        (Eq.trans past.flipped (Numbering.numberInRoundTrip names numbers variable number numbered)))

--| Every number below the array's size is some value's: [`Numbering.ofList`]'s `onto`. The values are
--| the elements of a list without repeats, so the element at position `i` is numbered `i`.
theorem Numbering.numberInOnto ∀ [auto ordV: Ord v] (distinct: List v)
    (d: List.Distinct distinct) (i: Nat)
    (small: i < distinct.length):
    ∃ (value: v) => Numbering.numberIn distinct.toArray
      (distinct.withIndex.map ((number, variable) => (variable, number)) |> .toMap)
      value
      = Some i :=
  let x := List.getLt distinct i [ok := small]
  let found: List.get distinct i = Some x := List.getLtGet distinct i small
  let pairs := distinct.withIndex.map ((number, variable) => (variable, number))
  let member: (x, i) ∈ pairs :=
    List.memMap distinct.withIndex (i, x) ((List.memWithIndex distinct i x).backward found) ((number, variable) =>
      (variable, number))
  let only: ∀ (other: Nat) => (x, other) ∈ pairs → other = i := other held =>
    Exists.elim
      (List.memMapElim ((number, variable) => (variable, number)) (x, other) distinct.withIndex held)
      (entry both =>
        match entry with
          | (j, y) =>
            let yx: y = x := Eq.cong Pair.fst both.right
            let jo: j = other := Eq.cong Pair.snd both.right
            let atJ: List.get distinct j = Some y := (List.memWithIndex distinct j y).forward both.left
            rewrite <- jo then List.distinctGetInjective distinct d j i x (rewrite yx at atJ then atJ) found)
  let looked: (distinct.withIndex.map ((number, variable) => (variable, number)) |> .toMap).get x = Some i :=
    rewrite List.toMapFromList pairs, Map.getFromList x pairs then Map.lookupLastAll x pairs i member only
  Witness x (rewrite looked, found, DecEq.refl x)

--| Numbers the values of `values` from 0 in their order, each once: the value
--| at position `i` of `values.unique` has number `i`.
def Numbering.ofList [auto ordV: Ord v] (values: List v): Numbering v :=
  let distinct := values.unique
  let names := distinct.toArray
  let numbers := distinct.withIndex.map ((number, variable) => (variable, number)) |> .toMap
  {
    size = names.size,
    number = Numbering.numberIn names numbers,
    decode = names.get,
    below = variable number numbered => Numbering.numberInBelow names numbers variable number numbered,
    roundTrip = variable number numbered => Numbering.numberInRoundTrip names numbers variable number numbered,
    onto = i small => Numbering.numberInOnto distinct (List.distinctUnique values) i small
  }

--| Numbers the values of a set from 0 in set order (`Set.toList`), each once: for positions, reading order.
def Numbering.ofSet [auto ordV: Ord v] (values: Set v): Numbering v := Numbering.ofList values.toList

--| `numberIn` finds a value that `numbers` maps to a number where `names` has it.
theorem Numbering.numberInSome ∀ [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat) (variable: v) (number: Nat)
    (got: numbers.get variable = Some number)
    (named: names.get number = Some variable):
    Numbering.numberIn names numbers variable = Some number :=
  rewrite got, named, DecEq.refl variable

--| [`Numbering.ofList`] numbers every value of the list.
theorem Numbering.ofListCovers ∀ [auto ordV: Ord v] (values: List v) (x: v)
    (member: x ∈ values):
    ∃ (number: Nat) => (Numbering.ofList values).number x = Some number :=
  let distinct := values.unique
  let swap := ((number, variable): (Nat, v)) => (variable, number)
  let pairs := distinct.withIndex.map swap
  let inDistinct: x ∈ distinct := (List.memUnique x values).backward member
  let (k, found) := List.getOfMem distinct x inDistinct
  let listed: (x, k) ∈ pairs :=
    List.memMap distinct.withIndex (k, x) ((List.memWithIndex distinct k x).backward found) swap
  let (j, last) := Map.lookupLastSome x pairs k listed
  let got: pairs.toMap.get x = Some j := Eq.trans (Map.getFromList x pairs) last
  let (pair, inIndexed, swapped) := List.memMapElim swap (x, j) distinct.withIndex (Map.lookupLastMem x pairs j last)
  match pair with
    | (number, variable) =>
      let sameVariable: variable = x := Eq.cong Pair.fst swapped
      let sameNumber: number = j := Eq.cong Pair.snd swapped
      let indexed: (j, x) ∈ distinct.withIndex := rewrite <- sameVariable, <- sameNumber then inIndexed
      (
        j,
        Numbering.numberInSome distinct.toArray pairs.toMap x j got ((List.memWithIndex distinct j x).forward indexed)
      )

--| [`Numbering.ofSet`] numbers every value of the set.
theorem Numbering.ofSetCovers ∀ [auto ordV: Ord v] (values: Set v) (x: v)
    (member: x ∈ values):
    ∃ (number: Nat) => (Numbering.ofSet values).number x = Some number :=
  Numbering.ofListCovers values.toList x ((Set.memToList values x).backward member)

test "Numbering.ofList numbers in order, each once" :=
  (Numbering.ofList [30, 10, 30, 20]).number 10 == Some 1
    ∧ (Numbering.ofList [30, 10, 30, 20]).decode 2 == Some 20
    ∧ (Numbering.ofList [30, 10, 30, 20]).size == 3
test "Numbering.ofList leaves other values unnumbered" := (Numbering.ofList [3, 1]).number 7 == None
test "Numbering.none numbers nothing" :=
  (Numbering.none: Numbering Nat).number 0 == None ∧ (Numbering.none: Numbering Nat).size == 0
test "Numbering.ofSet numbers in set order" :=
  (Numbering.ofSet (Set.fromList [30, 10, 30, 20])).number 20 == Some 1
    ∧ (Numbering.ofSet (Set.fromList [30, 10, 30, 20])).decode 0 == Some 10
    ∧ (Numbering.ofSet (Set.fromList [30, 10, 30, 20])).size == 3
