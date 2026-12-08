namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (
  Add,
  Bool,
  CommutativeRing,
  DecEq,
  Eq,
  Field,
  List,
  Map,
  Mul,
  Neg,
  Option,
  Result,
  Set,
  Sub,
  VectorSpace,
  Void
)

theorem totalMinus ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    [auto target: VectorSpace t k] (e other: LinearEquation v k d) (a: Map v t) (factor: k):
    total a (e.minus factor other).terms + target.scale factor (total a other.terms) = total a e.terms :=
  let folded := Map.Spec.foldLeft (minusStep factor) e.terms other.terms.toList
  let unfolded: Map.foldLeft other.terms e.terms (minusStep factor) = folded :=
    Map.foldLeftToList (minusStep factor) e.terms other.terms
  let listed: (e.minus factor other).terms.toList = folded.toList.filter (.snd != Add.zero) :=
    rewrite unfolded then Map.toListFilterList folded (_ coefficient => coefficient != Add.zero)
  let dropped: total a (e.minus factor other).terms = total a folded :=
    rewrite listed then
      termsTotalFilter a Add.zero folded.toList (.snd != Add.zero) (x c member kept => DecEq.neFalse c Add.zero kept)
  let mapped: termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) other.terms.toList)
    = target.scale factor (total a other.terms) :=
    calc termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) other.terms.toList)
      _ = termsTotal a (target.scale factor Add.zero) (Map.Spec.mapValues (c => factor * c) other.terms.toList) :=
        rewrite VectorSpace.scaleZeroRight factor
      _ = target.scale factor (total a other.terms) := termsTotalScale a factor Add.zero other.terms.toList
  rewrite dropped, <- mapped then minusFoldTotal a factor e.terms other.terms.toList

theorem totalScale ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    [auto target: VectorSpace t k] (e: LinearEquation v k d) (a: Map v t) (factor: k):
    total a (e.scale factor).terms = target.scale factor (total a e.terms) :=
  let listed: (e.scale factor).terms.toList = Map.Spec.mapValues (c => factor * c) e.terms.toList :=
    Map.toListMap (c => factor * c) e.terms
  calc total a (e.scale factor).terms
    _ = termsTotal a Add.zero (Map.Spec.mapValues (c => factor * c) e.terms.toList) := rewrite listed
    _ = termsTotal a (target.scale factor Add.zero) (Map.Spec.mapValues (c => factor * c) e.terms.toList) :=
      rewrite VectorSpace.scaleZeroRight factor
    _ = target.scale factor (total a e.terms) := termsTotalScale a factor Add.zero e.terms.toList

def coef [auto ordV: Ord v] [auto field: Field k] (terms: Map v k) (x: v): k := (terms.get x).getOrElse Add.zero

def indicator [auto ordV: Ord v] [auto field: Field k] (x: v): Map v k := Map.empty.insert x Mul.one

theorem totalIndicator ∀ [auto ordV: Ord v] [auto field: Field k] (terms: Map v k) (x: v):
    total [space := VectorSpace.ofField] (indicator x) terms = coef terms x :=
  Map.induction
    [p := m => total [space := VectorSpace.ofField] (indicator x) m = coef m x]
    byComputing
    (y c m before fresh =>
      calc total [space := VectorSpace.ofField] (indicator x) (m.insert y c)
        _ = total [space := VectorSpace.ofField] (indicator x) m
            + c * valueOr [space := VectorSpace.ofField] (indicator x) y :=
          totalInsertNew [space := VectorSpace.ofField] (indicator x) m y c fresh
        _ = coef (m.insert y c) x :=
          if same: y = x then
            let none: coef m x = Add.zero := rewrite <- same, fresh
            let one: valueOr [space := VectorSpace.ofField] (indicator x) x = Mul.one :=
              rewrite Map.getInsert x Mul.one Map.empty
            let got: coef (m.insert y c) x = c := rewrite same, Map.getInsert x c m
            calc total [space := VectorSpace.ofField] (indicator x) m
              + c * valueOr [space := VectorSpace.ofField] (indicator x) y
              _ = Add.zero + c * valueOr [space := VectorSpace.ofField] (indicator x) x := rewrite before, none, same
              _ = Add.zero + c * Mul.one := Eq.cong ((t: k) => (Add.zero: k) + c * t) one
              _ = c * Mul.one := Add.zeroAdd (c * Mul.one)
              _ = c := Mul.mulOne c
              _ = coef (m.insert y c) x := got.flipped
          else
            let zero: valueOr [space := VectorSpace.ofField] (indicator x) y = Add.zero :=
              rewrite Map.getInsertOther x Mul.one y same Map.empty
            let kept: coef (m.insert y c) x = coef m x := rewrite Map.getInsertOther y c x (eq => same eq.flipped) m
            calc total [space := VectorSpace.ofField] (indicator x) m
              + c * valueOr [space := VectorSpace.ofField] (indicator x) y
              _ = coef m x + c * Add.zero := rewrite before then Eq.cong ((t: k) => coef m x + c * t) zero
              _ = coef m x := rewrite CommutativeRing.mulZero c, Add.addZero (coef m x)
              _ = coef (m.insert y c) x := kept.flipped)
    terms

theorem coefMinusAdd ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (e other: LinearEquation v k d) (factor: k) (x: v):
    coef (e.minus factor other).terms x + factor * coef other.terms x = coef e.terms x :=
  rewrite <- totalIndicator (e.minus factor other).terms x,
      <- totalIndicator other.terms x,
      <- totalIndicator e.terms x then
    totalMinus [target := VectorSpace.ofField] e other (indicator x) factor

theorem coefMinus ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (e other: LinearEquation v k d) (factor: k) (x: v):
    coef (e.minus factor other).terms x = coef e.terms x - factor * coef other.terms x :=
  let asCoefs := coefMinusAdd e other factor x
  calc coef (e.minus factor other).terms x
    _ = coef (e.minus factor other).terms x + factor * coef other.terms x - factor * coef other.terms x :=
      (Sub.addSub _ _).flipped
    _ = coef e.terms x - factor * coef other.terms x := rewrite asCoefs

theorem coefScale ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (e: LinearEquation v k d) (factor: k) (x: v):
    coef (e.scale factor).terms x = factor * coef e.terms x :=
  rewrite Map.getMap e.terms x (c => factor * c) then
    match g: e.terms.get x with
      | None => (CommutativeRing.mulZero factor).flipped
      | Some c => byComputing

def Balanced [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (e: LinearEquation v k d):
    Prop :=
  total a e.terms = e.constant

theorem minusBack ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (e other: LinearEquation v k d) (a: Map v d) (factor: k)
    (difference: Balanced a (e.minus factor other))
    (balanced: Balanced a other):
    Balanced a e :=
  calc total a e.terms
    _ = total a (e.minus factor other).terms + space.scale factor (total a other.terms) :=
      (totalMinus e other a factor).flipped
    _ = (e.constant - space.scale factor other.constant) + space.scale factor other.constant :=
      rewrite difference, balanced
    _ = e.constant := Neg.subAdd _ _

theorem scaleBack ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (e: LinearEquation v k d) (a: Map v d) (factor: k)
    (nonzero: factor ≠ Add.zero)
    (scaled: Balanced a (e.scale factor)):
    Balanced a e :=
  calc total a e.terms
    _ = space.scale Mul.one (total a e.terms) := (space.scaleOne _).flipped
    _ = space.scale (Field.inv factor * factor) (total a e.terms) := rewrite Field.invMul factor nonzero
    _ = space.scale (Field.inv factor) (space.scale factor (total a e.terms)) := space.scaleMul _ _ _
    _ = space.scale (Field.inv factor) (total a (e.scale factor).terms) := rewrite totalScale e a factor
    _ = space.scale (Field.inv factor) (space.scale factor e.constant) := rewrite scaled
    _ = space.scale (Field.inv factor * factor) e.constant := (space.scaleMul _ _ _).flipped
    _ = space.scale Mul.one e.constant := rewrite Field.invMul factor nonzero
    _ = e.constant := space.scaleOne _

theorem reduceFoldBack ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (solved: Map v (LinearEquation v k d)) (acc: LinearEquation v k d) (entries: List (v, k))
    (rows: ∀ (row ∈ solved.values) => Balanced a row)
    (folded: Balanced a (Map.Spec.foldLeft (reduceStep solved) acc entries)):
    Balanced a acc :=
  match entries with
    | [] => folded
    | [(x, c), ..rest] =>
      match g: solved.get x with
        | Some row =>
          minusBack acc row a
            ((acc.terms.get x).getOrElse Add.zero)
            (reduceFoldBack a solved (acc.minus ((acc.terms.get x).getOrElse Add.zero) row) rest rows folded)
            (rows row ((Map.memValues solved row).backward (x, g)))
        | None => reduceFoldBack a solved acc rest rows folded

def Reduced [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (solved: Map v (LinearEquation v k d)):
    Prop :=
  ∀ (p: v) (row: LinearEquation v k d) => solved.get p = Some row
    → coef row.terms p = Mul.one
      ∧ ∀ (q: v) (other: LinearEquation v k d) => solved.get q = Some other → q ≠ p → coef row.terms q = Add.zero

theorem subMulOne ∀ [auto field: Field k] (c: k): c - c * Mul.one = Add.zero := rewrite Mul.mulOne c then Sub.subSelf c

theorem subMulZero ∀ [auto field: Field k] (c b: k): c - b * Add.zero = c :=
  rewrite CommutativeRing.mulZero b then Sub.subZero c

theorem reduceFoldClears ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (solved: Map v (LinearEquation v k d))
    (reduced: Reduced solved)
    (acc: LinearEquation v k d) (entries: List (v, k))
    (pending: ∀ (q: v) (row: LinearEquation v k d) => solved.get q = Some row
      → coef acc.terms q = Add.zero ∨ ∃ (c: k) => (q, c) ∈ entries):
    ∀ (q: v) (row: LinearEquation v k d) => solved.get q = Some row
      → coef (Map.Spec.foldLeft (reduceStep solved) acc entries).terms q = Add.zero :=
  match entries with
    | [] => q row got =>
      match pending q row got with
        | Inl zero => zero
        | Inr (_, member) => Void.impossible member
    | [(x, c), ..rest] =>
      match g: solved.get x with
        | Some rowX =>
          let factor := (acc.terms.get x).getOrElse Add.zero
          reduceFoldClears solved reduced (acc.minus factor rowX) rest (q row got =>
            rewrite coefMinus acc rowX factor q then
              if same: q = x then
                let one: coef rowX.terms q = Mul.one := rewrite same then (reduced x rowX g).left
                Inl (rewrite one, same then subMulOne factor)
              else
                let zero: coef rowX.terms q = Add.zero := (reduced x rowX g).right q row got same
                rewrite zero, subMulZero (coef acc.terms q) factor then
                  let earlier := pending q row got
                  match earlier with
                    | Inl cleared => Inl cleared
                    | Inr (c', member) =>
                      match member with
                        | Inl head => Void.impossible (same (Eq.cong Pair.fst head).flipped)
                        | Inr inRest => Inr (c', inRest))
        | None => reduceFoldClears solved reduced acc rest (q row got =>
          let earlier := pending q row got
          match earlier with
            | Inl cleared => Inl cleared
            | Inr (c', member) =>
              match member with
                | Inl head =>
                  let atX: solved.get x = Some row := rewrite Eq.cong Pair.fst head then got
                  Void.impossible (Option.noneNotSome _ (Eq.trans g.flipped atX))
                | Inr inRest => Inr (c', inRest))

theorem pivotOfMem ∀ [auto field: Field k] (entries: List (v, k)) (pivot: Aoc.Common.Linear.Pivot v k)
    (found: Aoc.Common.Linear.pivotOf entries = Some pivot):
    (pivot.variable, pivot.coefficient) ∈ entries :=
  match entries with
    | [(y, first), ..rest] =>
      match DecEq.split first Add.zero with
        | Inr nonzero =>
          let same: { variable = y, coefficient = first, nonzero } = pivot :=
            Option.someInjective (Eq.trans (Aoc.Common.Linear.pivotOf.eq2.ifTrue y first rest nonzero).flipped found)
          rewrite <- same then Inl byComputing
        | Inl zero =>
          Inr
            (pivotOfMem rest pivot
              (Eq.trans (Aoc.Common.Linear.pivotOf.eq2.ifFalse y first rest (nonzero => nonzero zero)).flipped found))

theorem reduceFoldCleared ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (solved: Map v (LinearEquation v k d))
    (reduced: Reduced solved)
    (equation: LinearEquation v k d) (q: v) (row: LinearEquation v k d)
    (got: solved.get q = Some row):
    coef (equation.terms.foldLeft equation (reduceStep solved)).terms q = Add.zero :=
  rewrite Map.foldLeftToList (reduceStep solved) equation equation.terms then
    reduceFoldClears solved reduced equation equation.terms.toList
      (q' row' got' =>
        match g: equation.terms.get q' with
          | None => Inl byComputing
          | Some c => Inr (c, (Map.memToList equation.terms q' c).backward g))
      q
      row
      got

theorem pivotFresh ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (solved: Map v (LinearEquation v k d))
    (reduced: Reduced solved)
    (equation: LinearEquation v k d) (pivot: Aoc.Common.Linear.Pivot v k)
    (found: Aoc.Common.Linear.pivotOf (equation.terms.foldLeft equation (reduceStep solved)).terms.toList = Some pivot):
    coef (equation.terms.foldLeft equation (reduceStep solved)).terms pivot.variable = pivot.coefficient
      ∧ solved.get pivot.variable = None :=
  let fold := equation.terms.foldLeft equation (reduceStep solved)
  let atPivot: coef fold.terms pivot.variable = pivot.coefficient :=
    rewrite (Map.memToList fold.terms pivot.variable pivot.coefficient).forward
      (pivotOfMem fold.terms.toList pivot found)
  Both atPivot
    (match g: solved.get pivot.variable with
      | None => byComputing
      | Some row =>
        Void.impossible
          (pivot.nonzero (Eq.trans atPivot.flipped (reduceFoldCleared solved reduced equation pivot.variable row g))))

theorem coefClear ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (pivot: Aoc.Common.Linear.Pivot v k) (row other: LinearEquation v k d) (q: v):
    coef (clearRow pivot row other).terms q = coef other.terms q - coef other.terms pivot.variable * coef row.terms q :=
  match g: other.terms.get pivot.variable with
    | Some c => coefMinus other row c q
    | None => rewrite CommutativeRing.zeroMul (coef row.terms q) then (Sub.subZero (coef other.terms q)).flipped

theorem reducedInsert ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (solved: Map v (LinearEquation v k d))
    (reduced: Reduced solved)
    (pivot: Aoc.Common.Linear.Pivot v k) (row: LinearEquation v k d)
    (fresh: solved.get pivot.variable = None)
    (rowOne: coef row.terms pivot.variable = Mul.one)
    (rowZeros: ∀ (q: v) (other: LinearEquation v k d) => solved.get q = Some other → coef row.terms q = Add.zero):
    Reduced ((solved.map (clearRow pivot row)).insert pivot.variable row) :=
  let cleared := solved.map (clearRow pivot row)
  let before: ∀ (q: v) (r: LinearEquation v k d) => (cleared.insert pivot.variable row).get q = Some r
    → q ≠ pivot.variable
    → ∃ (other: LinearEquation v k d) => solved.get q = Some other ∧ clearRow pivot row other = r :=
    q r got ne =>
      let mapped: (solved.get q).map (clearRow pivot row) = Some r := calc (solved.get q).map (clearRow pivot row)
        _ = cleared.get q := (Map.getMap solved q (clearRow pivot row)).flipped
        _ = (cleared.insert pivot.variable row).get q := (Map.getInsertOther pivot.variable row q ne cleared).flipped
        _ = Some r := got
      match g: solved.get q with | Some other => (other, Both byComputing (Option.someInjective mapped))
  p r got =>
    if atPivot: p = pivot.variable then
      let same: row = r :=
        Option.someInjective
          (calc Some row
            _ = (cleared.insert pivot.variable row).get pivot.variable :=
              (Map.getInsert pivot.variable row cleared).flipped
            _ = (cleared.insert pivot.variable row).get p :=
              (Eq.cong (x => (cleared.insert pivot.variable row).get x) atPivot).flipped
            _ = Some r := got)
      Both (rewrite <- same, atPivot then rowOne) (q o gotQ ne =>
        let (old, Both gotOld _) := before q o gotQ (eq => ne (Eq.trans eq atPivot.flipped))
        rewrite <- same then rowZeros q old gotOld)
    else
      let (other, Both gotOld isCleared) := before p r got atPivot
      let otherForm := reduced p other gotOld
      rewrite <- isCleared then
        Both
          (rewrite coefClear pivot row other p, otherForm.left, rowZeros p other gotOld then subMulZero Mul.one _)
          (q o gotQ ne =>
            rewrite coefClear pivot row other q then
              if qPivot: q = pivot.variable then rewrite qPivot, rowOne then subMulOne (coef other.terms pivot.variable)
              else
                let (old, Both gotQOld _) := before q o gotQ qPivot
                rewrite otherForm.right q old gotQOld ne, rowZeros q old gotQOld then subMulZero Add.zero _)

theorem rowCoefs ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (solved: Map v (LinearEquation v k d))
    (reduced: Reduced solved)
    (equation: LinearEquation v k d) (pivot: Aoc.Common.Linear.Pivot v k)
    (found: Aoc.Common.Linear.pivotOf (equation.terms.foldLeft equation (reduceStep solved)).terms.toList = Some pivot):
    coef
      ((equation.terms.foldLeft equation (reduceStep solved)).scale (Field.inv pivot.coefficient)).terms
      pivot.variable
      = Mul.one
      ∧ ∀ (q: v) (other: LinearEquation v k d) => solved.get q = Some other
        → coef ((equation.terms.foldLeft equation (reduceStep solved)).scale (Field.inv pivot.coefficient)).terms q
          = Add.zero :=
  let fold := equation.terms.foldLeft equation (reduceStep solved)
  let (atPivot, _) := pivotFresh solved reduced equation pivot found
  Both
    (rewrite coefScale fold (Field.inv pivot.coefficient) pivot.variable, atPivot then
      Field.invMul pivot.coefficient pivot.nonzero)
    (q other got =>
      rewrite coefScale fold (Field.inv pivot.coefficient) q, reduceFoldCleared solved reduced equation q other got then
        CommutativeRing.mulZero (Field.inv pivot.coefficient))

theorem reduceReduced ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved rows: Map v (LinearEquation v k d)) (pending: List (LinearEquation v k d))
    (reduced: Reduced solved)
    (result: Aoc.Common.Linear.reduce solved pending = Some rows):
    Reduced rows :=
  match pending with
    | [] => rewrite <- Option.someInjective result then reduced
    | [equation, ..rest] =>
      let resultAt: Aoc.Common.Linear.reduce solved [equation, ..rest] = Some rows := result
      let fold := equation.terms.foldLeft equation (reduceStep solved)
      match p: Aoc.Common.Linear.pivotOf fold.terms.toList with
        | None =>
          match z: fold.constant == Add.zero with
            | True =>
              reduceReduced solved rows rest reduced
                (Eq.trans (Aoc.Common.Linear.reduce.eq2.none.ifTrue solved equation rest p z).flipped resultAt)
        | Some pivot =>
          let row := fold.scale (Field.inv pivot.coefficient)
          let (_, fresh) := pivotFresh solved reduced equation pivot p
          let (rowOne, rowZeros) := rowCoefs solved reduced equation pivot p
          reduceReduced
            ((solved.map (clearRow pivot row)).insert pivot.variable row)
            rows
            rest
            (reducedInsert solved reduced pivot row fresh rowOne rowZeros)
            (Eq.trans (Aoc.Common.Linear.reduce.eq2.some solved equation rest pivot p).flipped resultAt)

theorem clearBack ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (pivot: Aoc.Common.Linear.Pivot v k) (row other: LinearEquation v k d) (a: Map v d)
    (cleared: Balanced a (clearRow pivot row other))
    (balanced: Balanced a row):
    Balanced a other :=
  match g: other.terms.get pivot.variable with
    | Some c => minusBack other row a c cleared balanced
    | None => cleared

theorem reduceBack ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved rows: Map v (LinearEquation v k d)) (pending: List (LinearEquation v k d)) (a: Map v d)
    (reduced: Reduced solved)
    (result: Aoc.Common.Linear.reduce solved pending = Some rows)
    (after: ∀ (row ∈ rows.values) => Balanced a row):
    (∀ (row ∈ solved.values) => Balanced a row) ∧ ∀ (e ∈ pending) => Balanced a e :=
  match pending with
    | [] =>
      let same: solved = rows := Option.someInjective result
      Both (rewrite same then after) (e member => Void.impossible member)
    | [equation, ..rest] =>
      let resultAt: Aoc.Common.Linear.reduce solved [equation, ..rest] = Some rows := result
      let fold := equation.terms.foldLeft equation (reduceStep solved)
      let back := (old: ∀ (row ∈ solved.values) => Balanced a row) (foldBalanced: Balanced a fold) =>
        reduceFoldBack a solved equation equation.terms.toList old
          (rewrite <- Map.foldLeftToList (reduceStep solved) equation equation.terms then foldBalanced)
      let combine: Balanced a equation → (∀ (e ∈ rest) => Balanced a e) → ∀ (e ∈ [equation, ..rest]) => Balanced a e :=
        eqBalanced restBalanced e member =>
          match member with
            | Inl same => rewrite <- same then eqBalanced
            | Inr inRest => restBalanced e inRest
      match p: Aoc.Common.Linear.pivotOf fold.terms.toList with
        | None =>
          match z: fold.constant == Add.zero with
            | True =>
              let (old, restBalanced) :=
                reduceBack solved rows rest a reduced
                  (Eq.trans (Aoc.Common.Linear.reduce.eq2.none.ifTrue solved equation rest p z).flipped resultAt)
                  after
              let foldBalanced: Balanced a fold := calc total a fold.terms
                _ = Add.zero := termsTotalZeros a Add.zero fold.terms.toList (x c member =>
                  pivotOfNoneZero fold.terms.toList x c p member)
                _ = fold.constant := (DecEq.sound z).flipped
              Both old (combine (back old foldBalanced) restBalanced)
        | Some pivot =>
          let row := fold.scale (Field.inv pivot.coefficient)
          let cleared := solved.map (clearRow pivot row)
          let next := cleared.insert pivot.variable row
          let (_, fresh) := pivotFresh solved reduced equation pivot p
          let (rowOne, rowZeros) := rowCoefs solved reduced equation pivot p
          let (nextBalanced, restBalanced) :=
            reduceBack next rows rest a
              (reducedInsert solved reduced pivot row fresh rowOne rowZeros)
              (Eq.trans (Aoc.Common.Linear.reduce.eq2.some solved equation rest pivot p).flipped resultAt)
              after
          let rowBalanced: Balanced a row :=
            nextBalanced row
              ((Map.memValues next row).backward (pivot.variable, Map.getInsert pivot.variable row cleared))
          let old: ∀ (r ∈ solved.values) => Balanced a r := r member =>
            let (key, got) := (Map.memValues solved r).forward member
            let ne: key ≠ pivot.variable := same =>
              Option.someNotNone _ (Eq.trans got.flipped (rewrite same then fresh))
            let atNext: next.get key = Some (clearRow pivot row r) := calc next.get key
              _ = cleared.get key := Map.getInsertOther pivot.variable row key ne cleared
              _ = (solved.get key).map (clearRow pivot row) := Map.getMap solved key (clearRow pivot row)
              _ = Some (clearRow pivot row r) := rewrite got
            clearBack pivot row r a (nextBalanced _ ((Map.memValues next _).backward (key, atNext))) rowBalanced
          let foldBalanced: Balanced a fold :=
            scaleBack fold a
              (Field.inv pivot.coefficient)
              (Field.invNonzero pivot.coefficient pivot.nonzero)
              rowBalanced
          Both old (combine (back old foldBalanced) restBalanced)

theorem totalSingle ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (a: Map v d)
    (x: v) (terms: Map v k)
    (others: ∀ (y: v) => y ≠ x → space.scale (coef terms y) (valueOr a y) = Add.zero):
    total a terms = space.scale (coef terms x) (valueOr a x) :=
  Map.induction
    [p := m =>
      (∀ (y: v) => y ≠ x → space.scale (coef m y) (valueOr a y) = Add.zero)
        → total a m = space.scale (coef m x) (valueOr a x)]
    (_ => (VectorSpace.scaleZeroLeft (valueOr a x)).flipped)
    (y c m before fresh rest =>
      let coefY: coef m y = Add.zero := rewrite fresh
      let coefNew: coef (m.insert y c) y = c := rewrite Map.getInsert y c m
      let restBefore: ∀ (z: v) => z ≠ x → space.scale (coef m z) (valueOr a z) = Add.zero := z ne =>
        if same: z = y then rewrite same, coefY then VectorSpace.scaleZeroLeft (valueOr a y)
        else
          let kept: coef (m.insert y c) z = coef m z := rewrite Map.getInsertOther y c z same m
          rewrite <- kept then rest z ne
      rewrite totalInsertNew a m y c fresh, before restBefore then
        if same: y = x then rewrite <- same, coefY, VectorSpace.scaleZeroLeft (valueOr a y), coefNew then Add.zeroAdd _
        else
          let kept: coef (m.insert y c) x = coef m x := rewrite Map.getInsertOther y c x (eq => same eq.flipped) m
          let gone: space.scale c (valueOr a y) = Add.zero := rewrite <- coefNew then rest y same
          rewrite kept, gone then Add.addZero _)
    terms
    others

def constants [auto ordV: Ord v] (rows: Map v (LinearEquation v k d)): Map v d := rows.map (.constant)

theorem witnessBalanced ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (rows: Map v (LinearEquation v k d))
    (reduced: Reduced rows)
    (x: v) (row: LinearEquation v k d)
    (got: rows.get x = Some row):
    Balanced (constants rows) row :=
  let valueAt: ∀ (y: v) => valueOr (constants rows) y = ((rows.get y).map (.constant)).getOrElse Add.zero := y =>
    rewrite Map.getMap rows y (.constant)
  calc total (constants rows) row.terms
    _ = space.scale (coef row.terms x) (valueOr (constants rows) x) := totalSingle (constants rows) x row.terms (y ne =>
      rewrite valueAt y then
        match g: rows.get y with
          | Some other => rewrite (reduced x row got).right y other g ne then VectorSpace.scaleZeroLeft _
          | None => VectorSpace.scaleZeroRight _)
    _ = space.scale Mul.one row.constant := rewrite valueAt x, got, (reduced x row got).left
    _ = row.constant := space.scaleOne _

theorem Linear.reduceConsistent ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (pending: List (LinearEquation v k d)) (rows: Map v (LinearEquation v k d))
    (result: Aoc.Common.Linear.reduce Map.empty pending = Some rows):
    ∀ (e ∈ pending) => Balanced (constants rows) e :=
  let start: Reduced (Map.empty: Map v (LinearEquation v k d)) := p row got =>
    Void.impossible (Option.noneNotSome _ got)
  let reduced := reduceReduced Map.empty rows pending start result
  (reduceBack Map.empty rows pending (constants rows) start result (row member =>
    let (x, got) := (Map.memValues rows row).forward member
    witnessBalanced rows reduced x row got)).right

theorem Linear.solveConsistent ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)) (values: Map v d)
    (solved: Aoc.Common.Linear.solve equations = Some values):
    ∃ (w: Map v d) => ∀ (e ∈ equations) => Balanced w e :=
  let sorted := equations.sortOn (.terms.size)
  let back: List.Perm equations sorted := p => (List.sortOnPerm equations (.terms.size) p).flipped
  match r: Aoc.Common.Linear.reduce Map.empty sorted with
    | Some rows => (
      constants rows,
      e member => Linear.reduceConsistent sorted rows r e (List.memPerm equations sorted back e member)
    )

theorem givenFoldFresh ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (known: Map v d)
    (acc: LinearEquation v k d) (entries: List (v, k))
    (fresh: ∀ (x: v) (c: k) => acc.terms.get x = Some c → known.get x = None):
    ∀ (x: v) (c: k) => (Map.Spec.foldLeft (givenStep known) acc entries).terms.get x = Some c → known.get x = None :=
  match entries with
    | [] => fresh
    | [(y, c), ..rest] =>
      match g: known.get y with
        | Some value => givenFoldFresh known { acc | constant = acc.constant - space.scale c value } rest fresh
        | None => givenFoldFresh known { acc | terms = acc.terms.insert y c } rest (x c' got =>
          match Map.getInsertCases acc.terms y c x c' got with
            | Inl (Both same _) => rewrite same then g
            | Inr old => fresh x c' old)

theorem givenBack ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (e: LinearEquation v k d) (known a: Map v d)
    (agree: ∀ (x: v) (value: d) => known.get x = Some value → a.get x = Some value)
    (balanced: Balanced a (e.given known)):
    Balanced a e :=
  let start: LinearEquation v k d := { terms = Map.empty, constant = e.constant }
  let unfolded: e.given known = Map.Spec.foldLeft (givenStep known) start e.terms.toList :=
    Map.foldLeftToList (givenStep known) start e.terms
  let result := Map.Spec.foldLeft (givenStep known) start e.terms.toList
  let resultBalanced: total a result.terms = result.constant := rewrite <- unfolded then balanced
  let swapped: e.constant + result.constant = total a e.terms + result.constant := calc e.constant + result.constant
    _ = result.constant + e.constant := Add.comm _ _
    _ = total a result.terms + e.constant := rewrite resultBalanced
    _ = total a Map.empty + result.constant + termsTotal a Add.zero e.terms.toList :=
      givenFoldTotal known a start e.terms.toList agree (Map.keysDistinct e.terms) (x c member => Map.getEmpty x)
    _ = Add.zero + result.constant + total a e.terms := byComputing
    _ = total a e.terms + result.constant := rewrite Add.zeroAdd result.constant then Add.comm _ _
  (Sub.addCancel _ _ result.constant swapped).flipped

--| Values for the equations with `known` put in, together with `known`, balance the equations
--| themselves.
theorem givenLift ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (known w: Map v d)
    (balanced: ∀ (e ∈ equations.map (.given known)) => Balanced w e):
    (∀ (x: v) (value: d) => known.get x = Some value → (known.union w).get x = Some value)
      ∧ ∀ (e ∈ equations) => Balanced (known.union w) e :=
  let a := known.union w
  let agree: ∀ (x: v) (value: d) => known.get x = Some value → a.get x = Some value := x value g =>
    rewrite Map.getUnion known x w, g
  Both agree (e member =>
    let start: LinearEquation v k d := { terms = Map.empty, constant = e.constant }
    let unfolded: e.given known = Map.Spec.foldLeft (givenStep known) start e.terms.toList :=
      Map.foldLeftToList (givenStep known) start e.terms
    let fresh: ∀ (x: v) (c: k) => (e.given known).terms.get x = Some c → known.get x = None :=
      rewrite unfolded then
        givenFoldFresh known start e.terms.toList (x c got => Void.impossible (Option.noneNotSome _ got))
    let same: total a (e.given known).terms = total w (e.given known).terms :=
      termsTotalAgree a w Add.zero (e.given known).terms.toList (x c member =>
        let none := fresh x c ((Map.memToList (e.given known).terms x c).forward member)
        rewrite Map.getUnion known x w, none)
    givenBack e known a agree
      (Eq.trans same (balanced (e.given known) (List.memMap equations e member (.given known)))))

theorem Linear.givenSolveConsistent ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)) (known values: Map v d)
    (solved: Aoc.Common.Linear.solve (equations.map (.given known)) = Some values):
    ∃ (a: Map v d) => (∀ (x: v) (value: d) => known.get x = Some value → a.get x = Some value)
      ∧ ∀ (e ∈ equations) => Balanced a e :=
  let (w, balanced) := Linear.solveConsistent (equations.map (.given known)) values solved
  (known.union w, givenLift equations known w balanced)

--| The system's propagator succeeds only where the equations, with the store's settled values put
--| in, have a solution: otherwise it empties the first variable of its scope.
theorem Constraint.linearSystemRan ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)) (p: Propagator v d)
    (inPropagators: p ∈ (Constraint.linearSystem equations).propagators)
    (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v)
    (applied: s.applyAll (p.narrow s changed) = Ok (next, narrowed))
    (declared: (Constraint.linearSystem equations).scope ⊆ s.variables) (x: v)
    (inScope: x ∈ (Constraint.linearSystem equations).scope):
    ∃ (a: Map v d) => ∀ (e ∈ equations) => Balanced a e :=
  match inPropagators with
    | Inl same =>
      rewrite <- same at applied then
        match sv: Aoc.Common.Linear.solve
          (equations.map (.given (s.settled (Constraint.linearSystem equations).scope))) with
          | Some values =>
            let (a, Both _ balanced) :=
              Linear.givenSolveConsistent equations (s.settled (Constraint.linearSystem equations).scope) values sv
            (a, balanced)
          | None =>
            match sc: (Constraint.linearSystem equations).scope with
              | [y, ..rest] =>
                let yIn: y ∈ s.variables := declared y (Inl byComputing)
                let failed: s.applyAll [Keep y Set.empty] = Err y := rewrite yIn
                Void.impossible (Result.errNotOk (Eq.trans failed.flipped applied))
    | Inr nothing => Void.impossible nothing
