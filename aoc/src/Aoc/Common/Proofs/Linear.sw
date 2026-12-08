--| Facts about linear elimination (`Aoc.Common.Linear`): putting in known values, scaling and
--| subtracting keep an equation holding; every row `reduce` produces holds wherever its inputs do,
--| and `None` means they can't all hold; what `solve` fixes every satisfying assignment has; and
--| `Constraint.linearSystem`'s propagator is lawful. Statements from
--| docs/reviews/constraint-solver-proofs.md, section 2 ("Linear").

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Add, Bool, DecEq, Eq, Field, List, Map, Neg, Option, Ordering, Set, Sub, VectorSpace, Void)

-- Scaling and adding, from the `VectorSpace` laws.

theorem addRightComm ∀ [auto field: Field k] [auto space: VectorSpace d k] (x y z: d): x + y + z = x + z + y := calc x
  + y
  + z
  _ = x + (y + z) := Add.assoc x y z
  _ = x + (z + y) := rewrite Add.comm y z
  _ = x + z + y := (Add.assoc x z y).flipped

-- Sums of terms as plain values.

--| `x`'s value, or zero where `a` has none.
def valueOr [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d) (x: v): d :=
  (a.get x).getOrElse Add.zero

--| `z` plus each term's coefficient times its variable's value (zero where it has none).
def termsTotal [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (z: d) (entries: List (v, k)):
    d :=
  Map.Spec.foldLeft (acc x c => acc + space.scale c (valueOr a x)) z entries

--| The terms' total under `a`.
def total [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d) (terms: Map v k): d :=
  termsTotal a Add.zero terms.toList

--| Every variable of the terms has a value.
def Covers [auto ordV: Ord v] (a: Map v d) (entries: List (v, k)): Prop :=
  ∀ (x: v) (c: k) => (x, c) ∈ entries → ∃ (y: d) => a.get x = Some y

theorem termsTotalShift ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (z t: d) (entries: List (v, k)):
    termsTotal a (z + t) entries = termsTotal a z entries + t :=
  match entries with
    | [] => byComputing
    | [(x, c), ..rest] =>
      let s := space.scale c (valueOr a x)
      calc termsTotal a (z + t) [(x, c), ..rest]
        _ = termsTotal a (z + t + s) rest := byComputing
        _ = termsTotal a (z + s + t) rest := rewrite addRightComm z t s
        _ = termsTotal a (z + s) rest + t := termsTotalShift a (z + s) t rest
        _ = termsTotal a z [(x, c), ..rest] + t := byComputing

theorem termsTotalCons ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d) (x: v)
    (c: k) (rest: List (v, k)):
    termsTotal a Add.zero [(x, c), ..rest] = termsTotal a Add.zero rest + space.scale c (valueOr a x) :=
  calc termsTotal a Add.zero [(x, c), ..rest]
    _ = termsTotal a (Add.zero + space.scale c (valueOr a x)) rest := byComputing
    _ = termsTotal a Add.zero rest + space.scale c (valueOr a x) :=
      termsTotalShift a Add.zero (space.scale c (valueOr a x)) rest

--| Where every variable has a value, `sum`'s fold is the plain total.
theorem sumFoldSome ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (z: d) (entries: List (v, k))
    (covers: Covers a entries):
    Map.Spec.foldLeft (sumStep a) (Some z) entries = Some (termsTotal a z entries) :=
  match entries with
    | [] => byComputing
    | [(x, c), ..rest] =>
      let (y, got) := covers x c (Inl byComputing)
      let step: sumStep a (Some z) x c = Some (z + space.scale c (valueOr a x)) := rewrite got
      rewrite step then sumFoldSome a (z + space.scale c (valueOr a x)) rest (x' c' m => covers x' c' (Inr m))

theorem sumOfCovers ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (a: Map v d)
    (covers: Covers a equation.terms.toList):
    equation.sum a = Some (total a equation.terms) :=
  calc equation.sum a
    _ = Map.Spec.foldLeft (sumStep a) (Some Add.zero) equation.terms.toList :=
      Map.foldLeftToList (sumStep a) (Some Add.zero) equation.terms
    _ = Some (total a equation.terms) := sumFoldSome a Add.zero equation.terms.toList covers

--| An equation holds where its variables have values and its terms add up to its constant.
theorem holdsOfTotal ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (a: Map v d)
    (covers: Covers a equation.terms.toList)
    (same: total a equation.terms = equation.constant):
    equation.holds a :=
  let summed: equation.sum a = Some equation.constant := rewrite <- same then sumOfCovers equation a covers
  rewrite summed then DecEq.refl (Some equation.constant)

--| Where an equation holds, its variables have values and its terms add up to its constant.
theorem totalOfHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (a: Map v d) (holds: equation.holds a):
    Covers a equation.terms.toList ∧ total a equation.terms = equation.constant :=
  let covers: Covers a equation.terms.toList := x c member =>
    match got: a.get x with
      | Some y => (y, byComputing)
      | None =>
        let named: x ∈ equation.terms.keys := List.memMap equation.terms.toList (x, c) member Pair.fst
        Void.impossible
          (Bool.falseNotTrue (Eq.trans (LinearEquation.holdsMissing equation a x named got).flipped holds))
  let summed: Some (total a equation.terms) = Some equation.constant :=
    Eq.trans (sumOfCovers equation a covers).flipped (DecEq.sound holds)
  (covers, Option.someInjective summed)

--| Inserting a new term into sorted entries adds its contribution. By induction on the entries,
--| following `Map.Spec.insertWith`: an equal key can't occur, the new one is absent.
theorem termsTotalInsert ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d) (z: d)
    (x: v) (c: k) (entries: List (v, k))
    (absent: Map.Tree.lookupList x entries = None):
    termsTotal a z (Map.Spec.insert x c entries) = termsTotal a z entries + space.scale c (valueOr a x) :=
  match entries with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      match o: Ord.compare x kk with
        | Less =>
          calc termsTotal a z [(x, c), (kk, vv), ..rest]
            _ = termsTotal a (z + space.scale c (valueOr a x)) [(kk, vv), ..rest] := byComputing
            _ = termsTotal a z [(kk, vv), ..rest] + space.scale c (valueOr a x) :=
              termsTotalShift a z (space.scale c (valueOr a x)) [(kk, vv), ..rest]
        | Greater =>
          let skipped: Map.Tree.lookupList x rest = None :=
            Eq.trans
              (Map.Spec.lookupSkip x kk vv rest (e => Ordering.greaterNotEqual (Eq.trans o.flipped e))).flipped
              absent
          termsTotalInsert a (z + space.scale vv (valueOr a kk)) x c rest skipped

--| Inserting a key the terms don't have adds its contribution.
theorem totalInsertNew ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (terms: Map v k) (x: v) (c: k)
    (absent: terms.get x = None):
    total a (terms.insert x c) = total a terms + space.scale c (valueOr a x) :=
  calc total a (terms.insert x c)
    _ = termsTotal a Add.zero (Map.Spec.insert x c terms.toList) := rewrite Map.toListInsert terms x c
    _ = total a terms + space.scale c (valueOr a x) :=
      termsTotalInsert a Add.zero x c terms.toList (Eq.trans (Map.getToList terms x).flipped absent)

--| Inserting a key, new or not, trades its old contribution (none for a new key) for the new one.
--| A key already there is removed first: both maps are then the smaller one with the key inserted
--| new (`Map.ext`), and `totalInsertNew` applies to each.
theorem totalInsert ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (terms: Map v k) (x: v) (c: k):
    total a (terms.insert x c) + space.scale ((terms.get x).getOrElse Add.zero) (valueOr a x)
      = total a terms + space.scale c (valueOr a x) :=
  match got: terms.get x with
    | None =>
      calc total a (terms.insert x c) + space.scale Add.zero (valueOr a x)
        _ = total a (terms.insert x c) := rewrite VectorSpace.scaleZeroLeft (valueOr a x) then Add.addZero _
        _ = total a terms + space.scale c (valueOr a x) := totalInsertNew a terms x c got
    | Some old =>
      let base := terms.remove x
      let gone: base.get x = None := Map.getRemove terms x
      let replaced: terms.insert x c = base.insert x c := Map.ext (terms.insert x c) (base.insert x c) (other =>
        if e: other = x then rewrite e then Eq.trans (Map.getInsert x c terms) (Map.getInsert x c base).flipped
        else
          calc (terms.insert x c).get other
            _ = terms.get other := Map.getInsertOther x c other e terms
            _ = base.get other := (Map.getRemoveOther terms x other e).flipped
            _ = (base.insert x c).get other := (Map.getInsertOther x c other e base).flipped)
      let restored: terms = base.insert x old := Map.ext terms (base.insert x old) (other =>
        if e: other = x then rewrite e then Eq.trans got (Map.getInsert x old base).flipped
        else
          calc terms.get other
            _ = base.get other := (Map.getRemoveOther terms x other e).flipped
            _ = (base.insert x old).get other := (Map.getInsertOther x old other e base).flipped)
      calc total a (terms.insert x c) + space.scale old (valueOr a x)
        _ = total a base + space.scale c (valueOr a x) + space.scale old (valueOr a x) :=
          rewrite replaced, totalInsertNew a base x c gone
        _ = total a base + space.scale old (valueOr a x) + space.scale c (valueOr a x) :=
          addRightComm (total a base) (space.scale c (valueOr a x)) (space.scale old (valueOr a x))
        _ = total a (base.insert x old) + space.scale c (valueOr a x) := rewrite totalInsertNew a base x old gone
        _ = total a terms + space.scale c (valueOr a x) :=
          Eq.cong (t => total a t + space.scale c (valueOr a x)) restored.flipped

--| Every variable of the map's terms has a value.
theorem coversInsert ∀ [auto ordV: Ord v] (a: Map v d) (terms: Map v k) (x: v) (c: k)
    (covers: Covers a terms.toList)
    (has: ∃ (y: d) => a.get x = Some y):
    Covers a (terms.insert x c).toList :=
  x' c' member =>
    match Map.getInsertCases terms x c x' c' ((Map.memToList (terms.insert x c) x' c').forward member) with
      | Inl (same, _) => rewrite same then has
      | Inr got => covers x' c' ((Map.memToList terms x' c').backward got)

-- `given`

--| `LinearEquation.given`'s step.
def givenStep [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (known: Map v d)
    (acc: LinearEquation v k d) (variable: v) (coefficient: k):
    LinearEquation v k d :=
  match known.get variable with
    | Some value => { acc | constant = acc.constant - space.scale coefficient value }
    | None => { acc | terms = acc.terms.insert variable coefficient }

--| `given`'s fold leaves only variables of the equation, which have values: by induction on the
--| entries, each insert adds a variable of the entries (`coversInsert`).
theorem givenFoldCovers ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (known a: Map v d)
    (acc: LinearEquation v k d) (entries: List (v, k))
    (coversAcc: Covers a acc.terms.toList)
    (coversEntries: Covers a entries):
    Covers a (Map.Spec.foldLeft (givenStep known) acc entries).terms.toList :=
  match entries with
    | [] => coversAcc
    | [(x, c), ..rest] =>
      let coversRest: Covers a rest := x' c' member => coversEntries x' c' (Inr member)
      match g: known.get x with
        | Some value =>
          givenFoldCovers known a { acc | constant = acc.constant - space.scale c value } rest coversAcc coversRest
        | None =>
          givenFoldCovers known a
            { acc | terms = acc.terms.insert x c }
            rest
            (coversInsert a acc.terms x c coversAcc (coversEntries x c (Inl byComputing)))
            coversRest

--| What `given`'s fold keeps: the terms it drops, at the known values, are taken off the constant.
--| By induction on the entries: a known variable's term moves to the constant (`Neg.subAdd`), and
--| an unknown one's is inserted fresh (`totalInsertNew`), the keys being distinct.
theorem givenFoldTotal ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (known a: Map v d)
    (acc: LinearEquation v k d) (entries: List (v, k))
    (agree: ∀ (x: v) (value: d) => known.get x = Some value → a.get x = Some value)
    (distinct: List.Distinct (entries.map Pair.fst))
    (fresh: ∀ (x: v) (c: k) => (x, c) ∈ entries → acc.terms.get x = None):
    total a (Map.Spec.foldLeft (givenStep known) acc entries).terms + acc.constant
      = total a acc.terms
        + (Map.Spec.foldLeft (givenStep known) acc entries).constant
        + termsTotal a Add.zero entries :=
  match entries with
    | [] => (Add.addZero (total a acc.terms + acc.constant)).flipped
    | [(x, c), ..rest] =>
      let s := space.scale c (valueOr a x)
      let freshRest: ∀ (x': v) (c': k) => (x', c') ∈ rest → acc.terms.get x' = None := x' c' member =>
        fresh x' c' (Inr member)
      match g: known.get x with
        | Some value =>
          let next: LinearEquation v k d := { acc | constant = acc.constant - space.scale c value }
          let atX: valueOr a x = value := rewrite agree x value g
          let result := Map.Spec.foldLeft (givenStep known) next rest
          let before: total a result.terms + next.constant
            = total a acc.terms + result.constant + termsTotal a Add.zero rest :=
            givenFoldTotal known a next rest agree distinct.right freshRest
          calc total a result.terms + acc.constant
            _ = total a result.terms + (next.constant + space.scale c value) :=
              rewrite Neg.subAdd acc.constant (space.scale c value)
            _ = total a result.terms + next.constant + space.scale c value := (Add.assoc _ _ _).flipped
            _ = total a acc.terms + result.constant + termsTotal a Add.zero rest + space.scale c value := rewrite before
            _ = total a acc.terms + result.constant + (termsTotal a Add.zero rest + s) :=
              rewrite atX then Add.assoc _ _ _
            _ = total a acc.terms + result.constant + termsTotal a Add.zero [(x, c), ..rest] :=
              rewrite termsTotalCons a x c rest
        | None =>
          let next: LinearEquation v k d := { acc | terms = acc.terms.insert x c }
          let freshNext: ∀ (x': v) (c': k) => (x', c') ∈ rest → next.terms.get x' = None := x' c' member =>
            let apart: x' ≠ x := same => distinct.left (rewrite <- same then List.memMap rest (x', c') member Pair.fst)
            Eq.trans (Map.getInsertOther x c x' apart acc.terms) (freshRest x' c' member)
          let result := Map.Spec.foldLeft (givenStep known) next rest
          let before: total a result.terms + acc.constant
            = total a next.terms + result.constant + termsTotal a Add.zero rest :=
            givenFoldTotal known a next rest agree distinct.right freshNext
          let inserted: total a next.terms = total a acc.terms + s :=
            totalInsertNew a acc.terms x c (fresh x c (Inl byComputing))
          calc total a result.terms + acc.constant
            _ = total a acc.terms + s + result.constant + termsTotal a Add.zero rest := rewrite before, inserted
            _ = total a acc.terms + result.constant + s + termsTotal a Add.zero rest :=
              rewrite addRightComm (total a acc.terms) s result.constant
            _ = total a acc.terms + result.constant + (termsTotal a Add.zero rest + s) :=
              rewrite Add.assoc (total a acc.terms + result.constant) s (termsTotal a Add.zero rest),
                  Add.comm s (termsTotal a Add.zero rest)
            _ = total a acc.terms + result.constant + termsTotal a Add.zero [(x, c), ..rest] :=
              rewrite termsTotalCons a x c rest

--| Putting known values in keeps what held. `given`'s fold moves each known term to the constant
--| and keeps the others (`givenFoldTotal`), so the terms left add up to the constant left; its
--| variables are the equation's, which have values (`givenFoldCovers`).
theorem LinearEquation.givenHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (e: LinearEquation v k d) (known a: Map v d)
    (agree: ∀ (x: v) (value: d) => known.get x = Some value → a.get x = Some value) (holds: e.holds a):
    (e.given known).holds a :=
  let (covers, same) := totalOfHolds e a holds
  let start: LinearEquation v k d := { terms = Map.empty, constant = e.constant }
  let unfolded: e.given known = Map.Spec.foldLeft (givenStep known) start e.terms.toList :=
    Map.foldLeftToList (givenStep known) start e.terms
  let result := Map.Spec.foldLeft (givenStep known) start e.terms.toList
  let kept: total a result.terms + e.constant = result.constant + e.constant := calc total a result.terms + e.constant
    _ = total a Map.empty + result.constant + termsTotal a Add.zero e.terms.toList :=
      givenFoldTotal known a start e.terms.toList agree (Map.keysDistinct e.terms) (x c member => Map.getEmpty x)
    _ = Add.zero + result.constant + total a e.terms := byComputing
    _ = result.constant + e.constant := rewrite same, Add.zeroAdd result.constant
  let balanced: total a result.terms = result.constant := Sub.addCancel _ _ e.constant kept
  let coversResult: Covers a result.terms.toList :=
    givenFoldCovers known a start e.terms.toList (x c member => Void.impossible member) covers
  rewrite unfolded then holdsOfTotal result a coversResult balanced

-- `scale`

--| Scaling every coefficient scales the total: by induction on the entries, each step by
--| `VectorSpace.scaleMul` and `scaleAdd`.
theorem termsTotalScale ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (factor: k) (z: d) (entries: List (v, k)):
    termsTotal a (space.scale factor z) (Map.Spec.mapValues (c => factor * c) entries)
      = space.scale factor (termsTotal a z entries) :=
  match entries with
    | [] => byComputing
    | [(x, c), ..rest] =>
      let step: space.scale factor z + space.scale (factor * c) (valueOr a x)
        = space.scale factor (z + space.scale c (valueOr a x)) :=
        rewrite space.scaleMul factor c (valueOr a x), space.scaleAdd factor z (space.scale c (valueOr a x))
      calc termsTotal a (space.scale factor z) (Map.Spec.mapValues (c => factor * c) [(x, c), ..rest])
        _ = termsTotal a
            (space.scale factor z + space.scale (factor * c) (valueOr a x))
            (Map.Spec.mapValues (c => factor * c) rest) := byComputing
        _ = termsTotal a
            (space.scale factor (z + space.scale c (valueOr a x)))
            (Map.Spec.mapValues (c => factor * c) rest) := rewrite step
        _ = space.scale factor (termsTotal a z [(x, c), ..rest]) :=
          termsTotalScale a factor (z + space.scale c (valueOr a x)) rest

theorem coversMapValues ∀ [auto ordV: Ord v] (a: Map v d) (f: k → k) (entries: List (v, k))
    (covers: Covers a entries):
    Covers a (Map.Spec.mapValues f entries) :=
  match entries with
    | [] => covers
    | [(x, c), ..rest] => x' c' member =>
      match member with
        | Inl same => rewrite <- Eq.cong Pair.fst same then covers x c (Inl byComputing)
        | Inr inRest => coversMapValues a f rest (x'' c'' m => covers x'' c'' (Inr m)) x' c' inRest

--| Scaling both sides keeps what held.
theorem LinearEquation.scaleHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (e: LinearEquation v k d) (a: Map v d) (factor: k) (holds: e.holds a):
    (e.scale factor).holds a :=
  let (covers, same) := totalOfHolds e a holds
  let listed: (e.scale factor).terms.toList = Map.Spec.mapValues (c => factor * c) e.terms.toList :=
    Map.toListMap (c => factor * c) e.terms
  let coversScaled: Covers a (e.scale factor).terms.toList :=
    rewrite listed then coversMapValues a (c => factor * c) e.terms.toList covers
  let scaled: total a (e.scale factor).terms = (e.scale factor).constant := calc total a (e.scale factor).terms
    _ = termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) e.terms.toList) := rewrite listed
    _ = termsTotal a (space.scale factor Add.zero) (Map.Spec.mapValues (c => factor * c) e.terms.toList) :=
      rewrite VectorSpace.scaleZeroRight factor
    _ = space.scale factor (total a e.terms) := termsTotalScale a factor Add.zero e.terms.toList
    _ = (e.scale factor).constant := rewrite same
  holdsOfTotal (e.scale factor) a coversScaled scaled

-- `minus`

--| Dropping terms with coefficient zero leaves the total as it was: by induction on the entries,
--| a dropped term adds zero (`VectorSpace.scaleZeroLeft`).
theorem termsTotalFilter ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d) (z: d)
    (entries: List (v, k)) (p: (v, k) → Bool)
    (dropsZero: ∀ (x: v) (c: k) => (x, c) ∈ entries → p (x, c) = False → c = Add.zero):
    termsTotal a z (entries.filter p) = termsTotal a z entries :=
  match entries with
    | [] => byComputing
    | [(x, c), ..rest] =>
      let dropsRest: ∀ (x': v) (c': k) => (x', c') ∈ rest → p (x', c') = False → c' = Add.zero := x' c' member =>
        dropsZero x' c' (Inr member)
      match kept: p (x, c) with
        | True => termsTotalFilter a (z + space.scale c (valueOr a x)) rest p dropsRest
        | False =>
          let zero: c = Add.zero := dropsZero x c (Inl byComputing) kept
          calc termsTotal a z (rest.filter p)
            _ = termsTotal a z rest := termsTotalFilter a z rest p dropsRest
            _ = termsTotal a (z + space.scale Add.zero (valueOr a x)) rest :=
              rewrite VectorSpace.scaleZeroLeft (valueOr a x), Add.addZero z
            _ = termsTotal a z [(x, c), ..rest] := rewrite zero

theorem coversFilter ∀ [auto ordV: Ord v] (a: Map v d) (entries: List (v, k)) (p: (v, k) → Bool)
    (covers: Covers a entries):
    Covers a (entries.filter p) :=
  x c member => covers x c (List.memFilter entries p member).left

--| `LinearEquation.minus`'s step, inserting one of `other`'s terms.
def minusStep [auto field: Field k] (factor: k) [auto ordV: Ord v] (acc: Map v k) (variable: v) (coefficient: k):
    Map v k :=
  acc.insert variable ((acc.get variable).getOrElse Add.zero - factor * coefficient)

--| What `minus`'s fold takes off: `factor` times the folded terms. By induction on the entries:
--| each insert trades the old coefficient for the new (`totalInsert`), and the two differ by
--| `factor` times the term's (`VectorSpace.addScale`).
theorem minusFoldTotal ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d) (factor: k)
    (acc: Map v k) (entries: List (v, k)):
    total a (Map.Spec.foldLeft (minusStep factor) acc entries)
      + termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) entries)
      = total a acc :=
  match entries with
    | [] => Add.addZero (total a acc)
    | [(x, c), ..rest] =>
      let y := valueOr a x
      let old := (acc.get x).getOrElse Add.zero
      let new := old - factor * c
      let next := acc.insert x new
      let result := Map.Spec.foldLeft (minusStep factor) next rest
      let mappedRest := termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) rest)
      let before: total a result + mappedRest = total a next := minusFoldTotal a factor next rest
      let traded: total a next + space.scale (factor * c) y + space.scale old y = total a acc + space.scale old y :=
        calc total a next + space.scale (factor * c) y + space.scale old y
          _ = total a next + space.scale old y + space.scale (factor * c) y := addRightComm _ _ _
          _ = total a acc + space.scale new y + space.scale (factor * c) y := rewrite totalInsert a acc x new
          _ = total a acc + (space.scale new y + space.scale (factor * c) y) := Add.assoc _ _ _
          _ = total a acc + space.scale (new + factor * c) y := rewrite space.addScale new (factor * c) y
          _ = total a acc + space.scale old y := rewrite Neg.subAdd old (factor * c)
      let afterStep: total a next + space.scale (factor * c) y = total a acc := Sub.addCancel _ _ _ traded
      calc total a result + termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) [(x, c), ..rest])
        _ = total a result + (mappedRest + space.scale (factor * c) y) :=
          rewrite termsTotalCons a x (factor * c) (Map.Spec.mapValues (c => factor * c) rest)
        _ = total a result + mappedRest + space.scale (factor * c) y := (Add.assoc _ _ _).flipped
        _ = total a next + space.scale (factor * c) y := rewrite before
        _ = total a acc := afterStep

theorem minusFoldCovers ∀ [auto ordV: Ord v] [auto field: Field k] (a: Map v d) (factor: k)
    (acc: Map v k) (entries: List (v, k))
    (coversAcc: Covers a acc.toList)
    (coversEntries: Covers a entries):
    Covers a (Map.Spec.foldLeft (minusStep factor) acc entries).toList :=
  match entries with
    | [] => coversAcc
    | [(x, c), ..rest] =>
      minusFoldCovers a factor
        (minusStep factor acc x c)
        rest
        (coversInsert a acc x
          ((acc.get x).getOrElse Add.zero - factor * c)
          coversAcc
          (coversEntries x c (Inl byComputing)))
        (x' c' member => coversEntries x' c' (Inr member))

--| Subtracting a multiple of an equation that holds keeps what held. The fold over `other`'s terms
--| takes off `factor` times their total (`minusFoldTotal`), which is `factor` times `other`'s
--| constant (`termsTotalScale`); dropping zero coefficients changes nothing (`termsTotalFilter`).
theorem LinearEquation.minusHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (e other: LinearEquation v k d) (a: Map v d) (factor: k)
    (one: e.holds a) (two: other.holds a):
    (e.minus factor other).holds a :=
  let (coversE, sameE) := totalOfHolds e a one
  let (coversOther, sameOther) := totalOfHolds other a two
  let folded := Map.Spec.foldLeft (minusStep factor) e.terms other.terms.toList
  let unfolded: Map.foldLeft other.terms e.terms (minusStep factor) = folded :=
    Map.foldLeftToList (minusStep factor) e.terms other.terms
  let listed: (e.minus factor other).terms.toList = folded.toList.filter (.snd != Add.zero) :=
    rewrite unfolded then Map.toListFilterList folded (_ coefficient => coefficient != Add.zero)
  let dropped: total a (e.minus factor other).terms = total a folded :=
    rewrite listed then
      termsTotalFilter a Add.zero folded.toList (.snd != Add.zero) (x c member kept => DecEq.neFalse c Add.zero kept)
  let mapped: termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) other.terms.toList)
    = space.scale factor other.constant :=
    calc termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) other.terms.toList)
      _ = termsTotal a (space.scale factor Add.zero) (Map.Spec.mapValues (c => factor * c) other.terms.toList) :=
        rewrite VectorSpace.scaleZeroRight factor
      _ = space.scale factor (total a other.terms) := termsTotalScale a factor Add.zero other.terms.toList
      _ = space.scale factor other.constant := rewrite sameOther
  let taken: total a folded + space.scale factor other.constant = total a e.terms :=
    rewrite <- mapped then minusFoldTotal a factor e.terms other.terms.toList
  let balanced: total a (e.minus factor other).terms = (e.minus factor other).constant := calc total a
    (e.minus factor other).terms
    _ = total a folded := dropped
    _ = total a folded + space.scale factor other.constant - space.scale factor other.constant :=
      (Sub.addSub _ _).flipped
    _ = e.constant - space.scale factor other.constant := rewrite taken, sameE
  let covers: Covers a (e.minus factor other).terms.toList :=
    rewrite listed then
      coversFilter a folded.toList
        (.snd != Add.zero)
        (minusFoldCovers a factor e.terms other.terms.toList coversE coversOther)
  holdsOfTotal (e.minus factor other) a covers balanced

-- `reduce`

--| `Linear.reduce`'s inner step: clear a variable some solved row is solved for.
def reduceStep [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved: Map v (LinearEquation v k d)) (acc: LinearEquation v k d) (variable: v) (coefficient: k):
    LinearEquation v k d :=
  match solved.get variable with
    | Some row => acc.minus ((acc.terms.get variable).getOrElse Add.zero) row
    | None => acc

--| A solved row with the new pivot's variable cleared.
def clearRow [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (pivot: Aoc.Common.Linear.Pivot v k) (row other: LinearEquation v k d):
    LinearEquation v k d :=
  match other.terms.get pivot.variable with
    | Some coefficient => other.minus coefficient row
    | None => other

--| Every row of `solved` holds.
def RowsHold [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (solved: Map v (LinearEquation v k d)):
    Prop :=
  ∀ (row: LinearEquation v k d) => row ∈ solved.values → row.holds a

theorem rowHoldsOfGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (solved: Map v (LinearEquation v k d)) (x: v) (row: LinearEquation v k d)
    (rowsHold: RowsHold a solved)
    (got: solved.get x = Some row):
    row.holds a :=
  rowsHold row ((Map.memValues solved row).backward (x, got))

--| Reducing an equation against solved rows that hold keeps it holding: by induction on the
--| entries, each step subtracts a multiple of a solved row (`minusHolds`) or does nothing.
theorem reduceFoldHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (solved: Map v (LinearEquation v k d)) (acc: LinearEquation v k d) (entries: List (v, k))
    (rowsHold: RowsHold a solved) (holds: acc.holds a):
    (Map.Spec.foldLeft (reduceStep solved) acc entries).holds a :=
  match entries with
    | [] => holds
    | [(x, c), ..rest] =>
      match g: solved.get x with
        | Some row =>
          reduceFoldHolds a solved
            (acc.minus ((acc.terms.get x).getOrElse Add.zero) row)
            rest
            rowsHold
            (LinearEquation.minusHolds acc row a
              ((acc.terms.get x).getOrElse Add.zero)
              holds
              (rowHoldsOfGet a solved x row rowsHold g))
        | None => reduceFoldHolds a solved acc rest rowsHold holds

--| Adding a row that holds, and clearing its variable from the others, keeps every row holding:
--| a row of the new map is the one added, or an old row, cleared by `minus` or left as it was.
theorem rowsHoldInsert ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (solved: Map v (LinearEquation v k d)) (pivot: Aoc.Common.Linear.Pivot v k) (row: LinearEquation v k d)
    (rowsHold: RowsHold a solved) (holds: row.holds a):
    RowsHold a ((solved.map (clearRow pivot row)).insert pivot.variable row) :=
  r member =>
    let (key, got) := (Map.memValues ((solved.map (clearRow pivot row)).insert pivot.variable row) r).forward member
    match Map.getInsertCases (solved.map (clearRow pivot row)) pivot.variable row key r got with
      | Inl (_, same) => rewrite same then holds
      | Inr mapped =>
        let viaMap: (solved.get key).map (clearRow pivot row) = Some r :=
          Eq.trans (Map.getMap solved key (clearRow pivot row)).flipped mapped
        match g: solved.get key with
          | Some other =>
            let cleared: clearRow pivot row other = r := Option.someInjective viaMap
            let otherHolds := rowHoldsOfGet a solved key other rowsHold g
            rewrite <- cleared then
              match h: other.terms.get pivot.variable with
                | Some coefficient => LinearEquation.minusHolds other row a coefficient otherHolds holds
                | None => otherHolds

--| Every row `reduce` produces holds wherever the inputs do. By induction on `pending`, through
--| `reduce`'s equations: the reduced equation holds (`reduceFoldHolds`), so does it scaled, and
--| so do the solved rows once cleared of its pivot (`rowsHoldInsert`).
theorem Linear.reduceConsequences ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (solved rows: Map v (LinearEquation v k d)) (pending: List (LinearEquation v k d))
    (a: Map v d) (before: ∀ (row: LinearEquation v k d) => row ∈ solved.values → row.holds a)
    (inputs: ∀ (e: LinearEquation v k d) => e ∈ pending → e.holds a)
    (reduced: Aoc.Common.Linear.reduce solved pending = Some rows):
    ∀ (row: LinearEquation v k d) => row ∈ rows.values → row.holds a :=
  match pending with
    | [] =>
      let same: solved = rows := Option.someInjective reduced
      rewrite <- same then before
    | [equation, ..rest] =>
      let reducedAt: Aoc.Common.Linear.reduce solved [equation, ..rest] = Some rows := reduced
      let inputsRest: ∀ (e: LinearEquation v k d) => e ∈ rest → e.holds a := e member => inputs e (Inr member)
      let fold := equation.terms.foldLeft equation (reduceStep solved)
      let foldHolds: fold.holds a :=
        rewrite Map.foldLeftToList (reduceStep solved) equation equation.terms then
          reduceFoldHolds a solved equation equation.terms.toList before (inputs equation (Inl byComputing))
      match p: Aoc.Common.Linear.pivotOf fold.terms.toList with
        | None =>
          match z: fold.constant == Add.zero with
            | True =>
              let step: Aoc.Common.Linear.reduce solved [equation, ..rest] = Aoc.Common.Linear.reduce solved rest :=
                Aoc.Common.Linear.reduce.eq2.none.ifTrue solved equation rest p z
              Linear.reduceConsequences solved rows rest a before inputsRest (Eq.trans step.flipped reducedAt)
        | Some pivot =>
          let row := fold.scale (Field.inv pivot.coefficient)
          let next: Map v (LinearEquation v k d) := (solved.map (clearRow pivot row)).insert pivot.variable row
          let step: Aoc.Common.Linear.reduce solved [equation, ..rest] = Aoc.Common.Linear.reduce next rest :=
            Aoc.Common.Linear.reduce.eq2.some solved equation rest pivot p
          let nextHold: RowsHold a next :=
            rowsHoldInsert a solved pivot row before
              (LinearEquation.scaleHolds fold a (Field.inv pivot.coefficient) foldHolds)
          Linear.reduceConsequences next rows rest a nextHold inputsRest (Eq.trans step.flipped reducedAt)

--| With no pivot, every coefficient is zero: by induction on the entries, through `pivotOf`'s
--| equations, a coefficient not zero would be the pivot.
theorem pivotOfNoneZero ∀ [auto field: Field k] (entries: List (v, k)) (x: v) (c: k)
    (none: Aoc.Common.Linear.pivotOf entries = None)
    (member: (x, c) ∈ entries):
    c = Add.zero :=
  match entries with
    | [(y, first), ..rest] =>
      match DecEq.split first Add.zero with
        | Inr nonzero =>
          Void.impossible
            (Option.someNotNone _ (Eq.trans (Aoc.Common.Linear.pivotOf.eq2.ifTrue y first rest nonzero).flipped none))
        | Inl zero =>
          let restNone: Aoc.Common.Linear.pivotOf rest = None :=
            Eq.trans (Aoc.Common.Linear.pivotOf.eq2.ifFalse y first rest (nonzero => nonzero zero)).flipped none
          match member with
            | Inl same => rewrite <- Eq.cong Pair.snd same then zero
            | Inr inRest => pivotOfNoneZero rest x c restNone inRest

--| Terms whose coefficients are all zero add nothing.
theorem termsTotalZeros ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (z: d) (entries: List (v, k))
    (zeros: ∀ (x: v) (c: k) => (x, c) ∈ entries → c = Add.zero):
    termsTotal a z entries = z :=
  match entries with
    | [] => byComputing
    | [(x, c), ..rest] =>
      let zero: c = Add.zero := zeros x c (Inl byComputing)
      calc termsTotal a z [(x, c), ..rest]
        _ = termsTotal a (z + space.scale Add.zero (valueOr a x)) rest := rewrite zero
        _ = termsTotal a z rest := rewrite VectorSpace.scaleZeroLeft (valueOr a x), Add.addZero z
        _ = z := termsTotalZeros a z rest (x' c' member => zeros x' c' (Inr member))

--| `None` means the inputs can't all hold. By induction on `pending`, as `reduceConsequences`:
--| `None` comes only from an equation reduced to no terms and a constant not zero, which can't
--| hold (`pivotOfNoneZero`, `termsTotalZeros`).
theorem Linear.reduceNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved: Map v (LinearEquation v k d)) (pending: List (LinearEquation v k d))
    (a: Map v d) (before: ∀ (row: LinearEquation v k d) => row ∈ solved.values → row.holds a)
    (reduced: Aoc.Common.Linear.reduce solved pending = None):
    ¬(∀ (e: LinearEquation v k d) => e ∈ pending → e.holds a) :=
  inputs =>
    match pending with
      | [equation, ..rest] =>
        let reducedAt: Aoc.Common.Linear.reduce solved [equation, ..rest] = None := reduced
        let inputsRest: ∀ (e: LinearEquation v k d) => e ∈ rest → e.holds a := e member => inputs e (Inr member)
        let fold := equation.terms.foldLeft equation (reduceStep solved)
        let foldHolds: fold.holds a :=
          rewrite Map.foldLeftToList (reduceStep solved) equation equation.terms then
            reduceFoldHolds a solved equation equation.terms.toList before (inputs equation (Inl byComputing))
        match p: Aoc.Common.Linear.pivotOf fold.terms.toList with
          | None =>
            match z: fold.constant == Add.zero with
              | True =>
                let step: Aoc.Common.Linear.reduce solved [equation, ..rest] = Aoc.Common.Linear.reduce solved rest :=
                  Aoc.Common.Linear.reduce.eq2.none.ifTrue solved equation rest p z
                Linear.reduceNone solved rest a before (Eq.trans step.flipped reducedAt) inputsRest
              | False =>
                let (_, same) := totalOfHolds fold a foldHolds
                let zeroTotal: total a fold.terms = Add.zero :=
                  termsTotalZeros a Add.zero fold.terms.toList (x c member =>
                    pivotOfNoneZero fold.terms.toList x c p member)
                DecEq.soundFalse fold.constant Add.zero z (Eq.trans same.flipped zeroTotal)
          | Some pivot =>
            let row := fold.scale (Field.inv pivot.coefficient)
            let next: Map v (LinearEquation v k d) := (solved.map (clearRow pivot row)).insert pivot.variable row
            let step: Aoc.Common.Linear.reduce solved [equation, ..rest] = Aoc.Common.Linear.reduce next rest :=
              Aoc.Common.Linear.reduce.eq2.some solved equation rest pivot p
            let nextHold: RowsHold a next :=
              rowsHoldInsert a solved pivot row before
                (LinearEquation.scaleHolds fold a (Field.inv pivot.coefficient) foldHolds)
            Linear.reduceNone next rest a nextHold (Eq.trans step.flipped reducedAt) inputsRest

-- `solve`

--| The equations, sorted as `eliminate` takes them, all hold where they do.
theorem sortedHold ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d))
    (a: Map v d) (holds: ∀ (e: LinearEquation v k d) => e ∈ equations → e.holds a):
    ∀ (e: LinearEquation v k d) => e ∈ equations.sortOn (.terms.size) → e.holds a :=
  let all: equations.all (.holds a) := (List.allReads equations (.holds a)).backward holds
  let sortedAll: (equations.sortOn (.terms.size)).all (.holds a) :=
    rewrite List.allPerm
          (equations.sortOn (.terms.size))
          equations
          (List.sortOnPerm equations (.terms.size))
          (.holds a) then
      all
  (List.allReads (equations.sortOn (.terms.size)) (.holds a)).forward sortedAll

--| A row of one term with coefficient one fixes its variable to its constant.
theorem fixedByRow ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (row: LinearEquation v k d) (a: Map v d) (x: v) (c: k) (holds: row.holds a)
    (single: row.terms.toList = [(x, c)])
    (one: c = Mul.one):
    a.get x = Some row.constant :=
  let (covers, same) := totalOfHolds row a holds
  let (y, got) := covers x c (rewrite single then Inl byComputing)
  let atX: valueOr a x = y := rewrite got
  let value: y = row.constant := calc y
    _ = space.scale Mul.one y := (space.scaleOne y).flipped
    _ = Add.zero + space.scale c (valueOr a x) := rewrite one, atX, Add.zeroAdd (space.scale Mul.one y)
    _ = total a row.terms := rewrite single
    _ = row.constant := same
  rewrite <- value then got

--| What `Linear.solve` reads off a row: its variable and constant, when it has one term, with
--| coefficient one.
def pickFixed [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (row: LinearEquation v k d):
    Option (v, d) :=
  match row.terms.toList with
    | [(variable, coefficient)] => if coefficient == Mul.one then Some (variable, row.constant) else None
    | _ => None

theorem pickFixedSome ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (row: LinearEquation v k d) (x: v) (value: d)
    (picked: pickFixed row = Some (x, value)):
    ∃ (c: k) => row.terms.toList = [(x, c)] ∧ c = Mul.one ∧ row.constant = value :=
  match t: row.terms.toList with
    | [(y, c)] =>
      match o: c == Mul.one with
        | True =>
          let same: (y, row.constant) = (x, value) := Option.someInjective picked
          let sameKey: y = x := Eq.cong Pair.fst same
          (c, rewrite <- sameKey then t, DecEq.sound o, Eq.cong Pair.snd same)

--| What `solve` fixes, every satisfying assignment has. `solve` reads its values off the rows
--| `reduce` produces, which hold wherever the equations do (`reduceConsequences`); a row of one
--| term with coefficient one fixes its variable (`fixedByRow`).
theorem Linear.solveForced ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (values a: Map v d) (x: v)
    (value: d) (holds: ∀ (e: LinearEquation v k d) => e ∈ equations → e.holds a)
    (solved: Aoc.Common.Linear.solve equations = Some values)
    (fixed: values.get x = Some value):
    a.get x = Some value :=
  match r: Aoc.Common.Linear.reduce Map.empty (equations.sortOn (.terms.size)) with
    | Some rows =>
      let rowsHold: ∀ (row: LinearEquation v k d) => row ∈ rows.values → row.holds a :=
        Linear.reduceConsequences Map.empty rows
          (equations.sortOn (.terms.size))
          a
          (row member => Void.impossible member)
          (sortedHold equations a holds)
          r
      let fixedList := rows.values.filterMap pickFixed
      let made: fixedList.toMap = values := Option.someInjective solved
      let found: Map.lookupLast x fixedList = Some value := calc Map.lookupLast x fixedList
        _ = fixedList.toMap.get x := (Map.getFromList x fixedList).flipped
        _ = values.get x := rewrite <- made
        _ = Some value := fixed
      let (row, inRows, picked) :=
        (List.memFilterMap pickFixed (x, value) rows.values).forward (lookupLastMem x fixedList value found)
      let (c, single, one, constant) := pickFixedSome row x value picked
      rewrite <- constant then fixedByRow row a x c (rowsHold row inRows) single one

--| `None` means no assignment satisfies every equation.
theorem Linear.solveNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (a: Map v d)
    (solved: Aoc.Common.Linear.solve equations = None):
    ¬(∀ (e: LinearEquation v k d) => e ∈ equations → e.holds a) :=
  holds =>
    match r: Aoc.Common.Linear.reduce Map.empty (equations.sortOn (.terms.size)) with
      | None =>
        Linear.reduceNone Map.empty
          (equations.sortOn (.terms.size))
          a
          (row member => Void.impossible member)
          r
          (sortedHold equations a holds)

-- `Constraint.linearSystem`

--| The values the propagator puts in are the assignment's, when every equation holds. A settled
--| variable of the scope is in some equation, so the assignment gives it a value
--| (`holdsMissing`); it is then a store variable, where its value is the settled one
--| (`Store.valueAdmits`).
theorem linearSystemAgrees ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (store: Store v d) (a: Assignment v d) (x: v) (value: d)
    (wf: Store.WellFormed v d store)
    (within: store.Admits a) (holds: ∀ (e: LinearEquation v k d) => e ∈ equations → e.holds a)
    (got: (store.settled (equations.flatMap (.terms.keys) |> .unique)).get x = Some value):
    a.get x = Some value :=
  let (inScope, settled) := settledGet store (equations.flatMap (.terms.keys) |> .unique) x value got
  let (equation, inEquations, named) :=
    (List.memFlatMap (.terms.keys) x equations).forward ((List.memUnique x _).forward inScope)
  match g: a.get x with
    | Some given =>
      let declared := Store.memOfGet store a x given within g
      Store.valueAdmits store a x value wf within declared settled
    | None =>
      Void.impossible
        (Bool.falseNotTrue
          (Eq.trans (LinearEquation.holdsMissing equation a x named g).flipped (holds equation inEquations)))

--| Every pruning of the propagator permits an assignment within the store under which every
--| equation holds. The values put in are the assignment's (`linearSystemAgrees`), so the equations
--| with them put in still hold (`givenHolds`): what `solve` fixes is the assignment's
--| (`solveForced`), and `solve` doesn't fail (`solveNone`).
theorem linearSystemPermits ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (p: Propagator v d)
    (member: p ∈ (Constraint.linearSystem equations: Constraint v d).propagators)
    (store: Store v d) (changed: Set v) (a: Assignment v d)
    (wf: Store.WellFormed v d store)
    (within: store.Admits a) (held: (Constraint.linearSystem equations: Constraint v d).holds a) (q: Pruning v d)
    (inPrunings: q ∈ p.narrow store changed):
    q.Permits store a :=
  match member with
    | Inl same =>
      let known := store.settled (equations.flatMap (.terms.keys) |> .unique)
      let allHold: ∀ (e: LinearEquation v k d) => e ∈ equations → e.holds a :=
        (List.allReads equations (.holds a)).forward held
      let givenAll: ∀ (e: LinearEquation v k d) => e ∈ equations.map (.given known) → e.holds a := e inGiven =>
        let (equation, inEquations, made) := List.memMapElim (.given known) e equations inGiven
        rewrite <- made then
          LinearEquation.givenHolds equation known a
            (x value got => linearSystemAgrees equations store a x value wf within allHold got)
            (allHold equation inEquations)
      rewrite <- same at inPrunings then
        match s: Aoc.Common.Linear.solve (equations.map (.given known)) with
          | Some values =>
            let listed: q ∈ values.toList.map (pair => Keep pair.fst (Set.singleton pair.snd)) := inPrunings
            let ((y, w), inValues, made) :=
              List.memMapElim (pair => Keep pair.fst (Set.singleton pair.snd)) q values.toList listed
            let fixed: values.get y = Some w := (Map.memToList values y w).forward inValues
            let forced: a.get y = Some w :=
              Linear.solveForced (equations.map (.given known)) values a y w givenAll s fixed
            rewrite <- made then
              (declared given got =>
                let sameGiven: w = given := Option.someInjective (Eq.trans forced.flipped got)
                rewrite <- sameGiven then Set.containsInsert w Set.empty)
          | None => Void.impossible (Linear.solveNone (equations.map (.given known)) a s givenAll)
    | Inr none => Void.impossible none

--| `linearSystem`'s propagator is lawful for its `holds`.
theorem Constraint.linearSystemLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)):
    (Constraint.linearSystem equations: Constraint v d).Lawful :=
  p member =>
    lawfulOfPermits p (Constraint.linearSystem equations).holds (store changed a wf within held q inPrunings =>
      linearSystemPermits equations p member store changed a wf within held q inPrunings)

--| `linear` is `linearSystem` of one equation.
theorem Constraint.linearLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equation: LinearEquation v k d):
    (Constraint.linear equation: Constraint v d).Lawful :=
  Constraint.linearSystemLawful [equation]

theorem totalInsertWith ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (terms: Map v k) (x: v) (c: k):
    total a (Map.insertWith terms x c Add.add) = total a terms + space.scale c (valueOr a x) :=
  let y := valueOr a x
  let old := (terms.get x).getOrElse Add.zero
  let new := Map.combine Add.add c (terms.get x)
  let same: Map.insertWith terms x c Add.add = terms.insert x new := Map.ext _ _ (key =>
    if at: key = x then
      rewrite at then Eq.trans (Map.getInsertWithCombine terms x c Add.add) (Map.getInsert x new terms).flipped
    else Eq.trans (Map.getInsertWithOther terms x c key at Add.add) (Map.getInsertOther x new key at terms).flipped)
  let split: space.scale new y = space.scale c y + space.scale old y := match got: terms.get x with
    | None => rewrite VectorSpace.scaleZeroLeft y, Add.addZero (space.scale c y)
    | Some o => space.addScale c o y
  let traded: total a (Map.insertWith terms x c Add.add) + space.scale old y
    = total a terms + space.scale c y + space.scale old y :=
    calc total a (Map.insertWith terms x c Add.add) + space.scale old y
      _ = total a (terms.insert x new) + space.scale old y := rewrite same
      _ = total a terms + space.scale new y := totalInsert a terms x new
      _ = total a terms + (space.scale c y + space.scale old y) := rewrite split
      _ = total a terms + space.scale c y + space.scale old y := (Add.assoc _ _ _).flipped
  Sub.addCancel _ _ _ traded

theorem totalFoldInsertWith ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (terms: Map v k) (entries: List (v, k)):
    total a (List.foldLeft entries terms (m entry => Map.insertWith m entry.fst entry.snd Add.add))
      = termsTotal a (total a terms) entries :=
  match entries with
    | [] => byComputing
    | [(x, c), ..rest] =>
      calc total a (List.foldLeft [(x, c), ..rest] terms (m entry => Map.insertWith m entry.fst entry.snd Add.add))
        _ = total a
            (List.foldLeft rest (Map.insertWith terms x c Add.add) (m entry =>
              Map.insertWith m entry.fst entry.snd Add.add)) := byComputing
        _ = termsTotal a (total a (Map.insertWith terms x c Add.add)) rest :=
          totalFoldInsertWith a (Map.insertWith terms x c Add.add) rest
        _ = termsTotal a (total a terms + space.scale c (valueOr a x)) rest := rewrite totalInsertWith a terms x c
        _ = termsTotal a (total a terms) [(x, c), ..rest] := byComputing

theorem LinearEquation.fromTermsTotal ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (terms: List (v, k)) (constant: d):
    total a (LinearEquation.fromTerms terms constant).terms = termsTotal a Add.zero terms :=
  let built := Map.fromListWith terms Add.add
  let listed: (LinearEquation.fromTerms terms constant).terms.toList = built.toList.filter (.snd != Add.zero) :=
    Map.toListFilterList built (_ coefficient => coefficient != Add.zero)
  calc total a (LinearEquation.fromTerms terms constant).terms
    _ = total a built :=
      rewrite listed then
        termsTotalFilter a Add.zero built.toList (.snd != Add.zero) (x c member kept => DecEq.neFalse c Add.zero kept)
    _ = termsTotal a (total a Map.empty) terms := totalFoldInsertWith a Map.empty terms
    _ = termsTotal a Add.zero terms := byComputing

theorem termsTotalAgree ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a b: Map v d)
    (z: d) (entries: List (v, k))
    (agree: ∀ (x: v) (c: k) => (x, c) ∈ entries → valueOr a x = valueOr b x):
    termsTotal a z entries = termsTotal b z entries :=
  match entries with
    | [] => byComputing
    | [(x, c), ..rest] =>
      calc termsTotal a z [(x, c), ..rest]
        _ = termsTotal a (z + space.scale c (valueOr a x)) rest := byComputing
        _ = termsTotal a (z + space.scale c (valueOr b x)) rest := rewrite agree x c (Inl byComputing)
        _ = termsTotal b (z + space.scale c (valueOr b x)) rest :=
          termsTotalAgree a b (z + space.scale c (valueOr b x)) rest (x' c' member => agree x' c' (Inr member))
        _ = termsTotal b z [(x, c), ..rest] := byComputing

theorem LinearEquation.fromTermsHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (terms: List (v, k)) (constant: d) (a: Map v d)
    (covers: Covers a (LinearEquation.fromTerms terms constant).terms.toList):
    (LinearEquation.fromTerms terms constant).holds a ↔ termsTotal a Add.zero terms = constant :=
  {
    forward = holds =>
      Eq.trans
        (LinearEquation.fromTermsTotal a terms constant).flipped
        (totalOfHolds (LinearEquation.fromTerms terms constant) a holds).right,
    backward = same =>
      holdsOfTotal
        (LinearEquation.fromTerms terms constant)
        a
        covers
        (Eq.trans (LinearEquation.fromTermsTotal a terms constant) same)
  }
