namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Add, Bool, DecEq, Eq, Field, List, Map, Mul, Option, Result, Set, VectorSpace, Void)

--| No term has coefficient zero, so every variable in the terms takes part.
def NonzeroTerms [auto ordV: Ord v] [auto field: Field k] (e: LinearEquation v k d): Prop :=
  ∀ (x: v) (c: k) => e.terms.get x = Some c → c ≠ Add.zero

def AllNonzero [auto ordV: Ord v] [auto field: Field k] (rows: Map v (LinearEquation v k d)): Prop :=
  ∀ (p: v) (row: LinearEquation v k d) => rows.get p = Some row → NonzeroTerms row

theorem minusNonzero ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (e other: LinearEquation v k d) (factor: k):
    NonzeroTerms (e.minus factor other) :=
  x c got =>
    let filtered :=
      Option.filterEqSome _ _ (Eq.trans (Map.getFilter _ x (_ coefficient => coefficient != Add.zero)).flipped got)
    DecEq.neTrue filtered.right

theorem scaleNonzero ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (e: LinearEquation v k d) (factor: k)
    (nonzeroFactor: factor ≠ Add.zero)
    (nonzero: NonzeroTerms e):
    NonzeroTerms (e.scale factor) :=
  x c got =>
    let mapped: (e.terms.get x).map (c' => factor * c') = Some c :=
      Eq.trans (Map.getMap e.terms x (c' => factor * c')).flipped got
    match g: e.terms.get x with
      | Some original =>
        let same: factor * original = c := Option.someInjective mapped
        zero =>
          match Field.mulEqZero factor original (Eq.trans same zero) with
            | Inl f => nonzeroFactor f
            | Inr o => nonzero x original g o

theorem reduceFoldNonzero ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved: Map v (LinearEquation v k d)) (acc: LinearEquation v k d) (entries: List (v, k))
    (nonzero: NonzeroTerms acc):
    NonzeroTerms (Map.Spec.foldLeft (reduceStep solved) acc entries) :=
  match entries with
    | [] => nonzero
    | [(x, c), ..rest] =>
      match g: solved.get x with
        | Some row =>
          reduceFoldNonzero solved (acc.minus ((acc.terms.get x).getOrElse Add.zero) row) rest (minusNonzero _ _ _)
        | None => reduceFoldNonzero solved acc rest nonzero

--| Elimination keeps coefficients nonzero: each row is a difference, which drops zeros, or a
--| nonzero multiple of an equation whose coefficients were nonzero.
theorem reduceNonzero ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved rows: Map v (LinearEquation v k d)) (pending: List (LinearEquation v k d))
    (reduced: Reduced solved)
    (before: AllNonzero solved) (inputs: ∀ (e ∈ pending) => NonzeroTerms e)
    (result: Aoc.Common.Linear.reduce solved pending = Some rows):
    AllNonzero rows :=
  match pending with
    | [] => rewrite <- Option.someInjective result then before
    | [equation, ..rest] =>
      let resultAt: Aoc.Common.Linear.reduce solved [equation, ..rest] = Some rows := result
      let fold := equation.terms.foldLeft equation (reduceStep solved)
      let foldNonzero: NonzeroTerms fold :=
        rewrite Map.foldLeftToList (reduceStep solved) equation equation.terms then
          reduceFoldNonzero solved equation equation.terms.toList (inputs equation (Inl byComputing))
      let restInputs: ∀ (e ∈ rest) => NonzeroTerms e := e member => inputs e (Inr member)
      match p: Aoc.Common.Linear.pivotOf fold.terms.toList with
        | None =>
          match z: fold.constant == Add.zero with
            | True =>
              reduceNonzero solved rows rest reduced before restInputs
                (Eq.trans (Aoc.Common.Linear.reduce.eq2.none.ifTrue solved equation rest p z).flipped resultAt)
        | Some pivot =>
          let row := fold.scale (Field.inv pivot.coefficient)
          let (_, fresh) := pivotFresh solved reduced equation pivot p
          let (rowOne, rowZeros) := rowCoefs solved reduced equation pivot p
          let rowNonzero: NonzeroTerms row :=
            scaleNonzero fold
              (Field.inv pivot.coefficient)
              (Field.invNonzero pivot.coefficient pivot.nonzero)
              foldNonzero
          let cleared := solved.map (clearRow pivot row)
          let nextNonzero: AllNonzero (cleared.insert pivot.variable row) := q other got =>
            match Map.getInsertCases cleared pivot.variable row q other got with
              | Inl (Both _ same) => rewrite same then rowNonzero
              | Inr old =>
                let mapped: (solved.get q).map (clearRow pivot row) = Some other :=
                  Eq.trans (Map.getMap solved q (clearRow pivot row)).flipped old
                match g: solved.get q with
                  | Some original =>
                    let made: clearRow pivot row original = other := Option.someInjective mapped
                    rewrite <- made then
                      match c: original.terms.get pivot.variable with
                        | Some coefficient => minusNonzero original row coefficient
                        | None => before q original g
          reduceNonzero
            (cleared.insert pivot.variable row)
            rows
            rest
            (reducedInsert solved reduced pivot row fresh rowOne rowZeros)
            nextNonzero
            restInputs
            (Eq.trans (Aoc.Common.Linear.reduce.eq2.some solved equation rest pivot p).flipped resultAt)

--| Elimination of more equations carries on from the rows of the first ones.
theorem reduceAppend ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved rows: Map v (LinearEquation v k d)) (pending more: List (LinearEquation v k d))
    (result: Aoc.Common.Linear.reduce solved pending = Some rows):
    Aoc.Common.Linear.reduce solved (pending ++ more) = Aoc.Common.Linear.reduce rows more :=
  match pending with
    | [] => rewrite <- Option.someInjective result
    | [equation, ..rest] =>
      let resultAt: Aoc.Common.Linear.reduce solved [equation, ..rest] = Some rows := result
      let fold := equation.terms.foldLeft equation (reduceStep solved)
      match p: Aoc.Common.Linear.pivotOf fold.terms.toList with
        | None =>
          match z: fold.constant == Add.zero with
            | True =>
              reduceAppend solved rows rest more
                (Eq.trans (Aoc.Common.Linear.reduce.eq2.none.ifTrue solved equation rest p z).flipped resultAt)
        | Some pivot =>
          let row := fold.scale (Field.inv pivot.coefficient)
          reduceAppend
            ((solved.map (clearRow pivot row)).insert pivot.variable row)
            rows
            rest
            more
            (Eq.trans (Aoc.Common.Linear.reduce.eq2.some solved equation rest pivot p).flipped resultAt)

theorem pivotOfNone ∀ [auto field: Field k] (entries: List (v, k))
    (none: Aoc.Common.Linear.pivotOf entries = None)
    (x: v) (c: k)
    (member: (x, c) ∈ entries):
    c = Add.zero :=
  match entries with
    | [(y, first), ..rest] =>
      let split := DecEq.split first Add.zero
      match split with
        | Inl zero =>
          let restNone: Aoc.Common.Linear.pivotOf rest = None :=
            Eq.trans (Aoc.Common.Linear.pivotOf.eq2.ifFalse y first rest (nonzero => nonzero zero)).flipped none
          match member with
            | Inl here => Eq.trans (Eq.cong Pair.snd here).flipped zero
            | Inr later => pivotOfNone rest restNone x c later
        | Inr nonzero =>
          Void.impossible
            (Option.someNotNone _ (Eq.trans (Aoc.Common.Linear.pivotOf.eq2.ifTrue y first rest nonzero).flipped none))

--| `x = value`.
def fixAt [auto ordV: Ord v] [auto field: Field k] (x: v) (value: d): LinearEquation v k d :=
  { terms = indicator x, constant = value }

--| A row solved for `x` that isn't just `x = c` has another variable, with a nonzero coefficient.
theorem otherTerm ∀ [auto ordV: Ord v] [auto field: Field k] (terms: Map v k) (x: v)
    (one: coef terms x = Mul.one)
    (notSingle: terms.toList ≠ [(x, Mul.one)]):
    ∃ (y: v) (c: k) => terms.get y = Some c ∧ y ≠ x :=
  match h: terms.toList.filter (.fst != x) with
    | [(y, c), ..more] =>
      let (member, apart) := List.memFilterElim terms.toList (.fst != x) (rewrite h then Inl byComputing)
      (y, c, Both ((Map.memToList terms y c).forward member) (DecEq.neTrue apart))
    | [] =>
      let atX: terms.get x = Some Mul.one := match g: terms.get x with
        | Some c => Eq.cong Some one
        | None => Void.impossible (Field.zeroNeOne one)
      let single: terms = Map.empty.insert x Mul.one := Map.ext terms (Map.empty.insert x Mul.one) (key =>
        if same: key = x then rewrite same, atX, Map.getInsert Map.empty x Mul.one
        else
          rewrite Map.getInsertOther Map.empty x Mul.one key same, Map.getEmpty key then
            match g: terms.get key with
              | None => byComputing
              | Some c =>
                let kept :=
                  List.memFilterIntro terms.toList
                    (.fst != x)
                    ((Map.memToList terms key c).backward g)
                    (match d: ((key != x): Bool) with
                      | True => byComputing
                      | False => Void.impossible (same (DecEq.neFalse key x d)))
                Void.impossible (rewrite h at kept then kept))
      Void.impossible (notSingle (rewrite single))

theorem fixEntry ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (rows: Map v (LinearEquation v k d))
    (reduced: Reduced rows)
    (nonzero: AllNonzero rows) (x: v)
    (unsolved: ∀ (row: LinearEquation v k d) => rows.get x = Some row → row.terms.toList ≠ [(x, Mul.one)]) (value: d):
    ∃ (y: v) (c: k) => (reduceStep rows (fixAt x value) x Mul.one).terms.get y = Some c ∧ c ≠ Add.zero :=
  match g: rows.get x with
    | None => (x, Mul.one, Both (Map.getInsert Map.empty x Mul.one) (zero => Field.zeroNeOne zero.flipped))
    | Some row =>
      let fix: LinearEquation v k d := fixAt x value
      let factor: (fix.terms.get x).getOrElse Add.zero = Mul.one := rewrite Map.getInsert Map.empty x Mul.one
      let (y, c, Both got apart) := otherTerm row.terms x (reduced x row g).left (unsolved row g)
      let difference := fix.minus Mul.one row
      let atY: coef difference.terms y + Mul.one * c = Add.zero := calc coef difference.terms y + Mul.one * c
        _ = coef difference.terms y + Mul.one * coef row.terms y := rewrite got
        _ = coef fix.terms y := coefMinusAdd fix row Mul.one y
        _ = Add.zero := rewrite Map.getInsertOther Map.empty x Mul.one y apart
      let cNonzero := nonzero x row g y c got
      let differenceAt: coef difference.terms y ≠ Add.zero := zero =>
        cNonzero
          (calc c
            _ = Mul.one * c := (Mul.oneMul c).flipped
            _ = Add.zero + Mul.one * c := (Add.zeroAdd _).flipped
            _ = coef difference.terms y + Mul.one * c := rewrite zero
            _ = Add.zero := atY)
      rewrite factor then
        match h: difference.terms.get y with
          | Some d => (y, d, Both h (zero => differenceAt zero))
          | None => Void.impossible (differenceAt byComputing)

--| Rows from elimination that don't solve `x` outright leave room to add `x = value`, for any
--| value: `x` is either no row's pivot, or its row has another variable.
theorem reduceFix ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (rows: Map v (LinearEquation v k d))
    (reduced: Reduced rows)
    (nonzero: AllNonzero rows) (x: v)
    (unsolved: ∀ (row: LinearEquation v k d) => rows.get x = Some row → row.terms.toList ≠ [(x, Mul.one)]) (value: d):
    ∃ (after: Map v (LinearEquation v k d)) => Aoc.Common.Linear.reduce rows [fixAt x value] = Some after :=
  let fix: LinearEquation v k d := fixAt x value
  let fold := fix.terms.foldLeft fix (reduceStep rows)
  let unfolded: fold = reduceStep rows fix x Mul.one := rewrite Map.foldLeftToList (reduceStep rows) fix fix.terms
  let (y, c, Both got nonzeroC) := fixEntry rows reduced nonzero x unsolved value
  let member: (y, c) ∈ fold.terms.toList := (Map.memToList fold.terms y c).backward (rewrite unfolded then got)
  match p: Aoc.Common.Linear.pivotOf fold.terms.toList with
    | Some pivot =>
      let row := fold.scale (Field.inv pivot.coefficient)
      ((rows.map (clearRow pivot row)).insert pivot.variable row, Aoc.Common.Linear.reduce.eq2.some rows fix [] pivot p)
    | None => Void.impossible (nonzeroC (pivotOfNone fold.terms.toList p y c member))

--| A balancing assignment still balances with a variable the terms don't mention changed.
theorem balancedInsertFresh ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (a: Map v d) (e: LinearEquation v k d) (x: v) (value: d)
    (fresh: e.terms.get x = None)
    (balanced: Balanced a e):
    Balanced (a.insert x value) e :=
  Eq.trans
    (termsTotalAgree (a.insert x value) a Add.zero e.terms.toList (y c member =>
      let got := (Map.memToList e.terms y c).forward member
      let apart: y ≠ x := same => Option.someNotNone c (Eq.trans got.flipped (rewrite same then fresh))
      rewrite Map.getInsertOther a x value y apart))
    balanced

--| What `Linear.solve` reads off a row: its variable and value, if the row is `x = c`.
def solvedPair [auto ordV: Ord v] [auto field: Field k] (row: LinearEquation v k d): Option (v, d) :=
  match row.terms.toList with
    | [(variable, coefficient)] => if coefficient == Mul.one then Some (variable, row.constant) else None
    | _ => None

theorem pickSingle ∀ [auto ordV: Ord v] [auto field: Field k] (row: LinearEquation v k d) (x: v)
    (single: row.terms.toList = [(x, Mul.one)]):
    solvedPair row = Some (x, row.constant) :=
  match t: row.terms.toList with
    | [(variable, coefficient)] =>
      let pair: (variable, coefficient) = (x, Mul.one) := Eq.cong (.headOr (variable, coefficient)) single
      rewrite Eq.cong Pair.fst pair, Eq.cong Pair.snd pair, DecEq.refl (Mul.one: k)

--| When elimination doesn't solve `x`, the equations leave it free: some values balancing them
--| all give it any value wanted. Coefficients must be nonzero, or a term `0·y` could hide that a
--| row fixes `x`. The proof adds `x = value` and shows elimination still succeeds.
theorem Linear.solveFree ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (nonzero: ∀ (e ∈ equations) => NonzeroTerms e) (values: Map v d)
    (solved: Aoc.Common.Linear.solve equations = Some values) (x: v)
    (missing: values.get x = None) (value: d):
    ∃ (w: Map v d) => (∀ (e ∈ equations) => Balanced w e) ∧ valueOr w x = value :=
  let sorted := equations.sortOn (.terms.size)
  let back: List.Perm equations sorted := p => (List.sortOnPerm equations (.terms.size) p).flipped
  let start: Reduced (Map.empty: Map v (LinearEquation v k d)) := p row got =>
    Void.impossible (Option.noneNotSome _ got)
  let startNonzero: AllNonzero (Map.empty: Map v (LinearEquation v k d)) := p row got =>
    Void.impossible (Option.noneNotSome _ got)
  let sortedNonzero: ∀ (e ∈ sorted) => NonzeroTerms e := e member =>
    nonzero e (List.memPermElim sorted equations (List.sortOnPerm equations (.terms.size)) e member)
  match r: Aoc.Common.Linear.reduce Map.empty sorted with
    | Some rows =>
      let reduced := reduceReduced Map.empty rows sorted start r
      let rowsNonzero := reduceNonzero Map.empty rows sorted start startNonzero sortedNonzero r
      let picked := rows.values.filterMap solvedPair
      let computed: Aoc.Common.Linear.solve equations = Some picked.toMap := rewrite r
      let valuesAre: picked.toMap = values := Option.someInjective (Eq.trans computed.flipped solved)
      let unsolved: ∀ (row: LinearEquation v k d) => rows.get x = Some row → row.terms.toList ≠ [(x, Mul.one)] :=
        row g single =>
          let chosen: solvedPair row = Some (x, row.constant) := pickSingle row x single
          let member: (x, row.constant) ∈ picked :=
            List.memFilterMapIntro solvedPair row
              (x, row.constant)
              rows.values
              ((Map.memValues rows row).backward (x, g))
              chosen
          let (found, look) := Map.lookupLastSome x picked row.constant member
          Option.noneNotSome found
            (Eq.trans missing.flipped (rewrite <- valuesAre then Eq.trans (Map.getFromList x picked) look))
      let (after, fixed) := reduceFix rows reduced rowsNonzero x unsolved value
      let fix: LinearEquation v k d := fixAt x value
      let extended: Aoc.Common.Linear.reduce Map.empty (sorted ++ [fix]) = Some after :=
        Eq.trans (reduceAppend Map.empty rows sorted [fix] r) fixed
      let balanced := Linear.reduceConsistent (sorted ++ [fix]) after extended
      let w := constants after
      let atX: valueOr w x = value := calc valueOr w x
        _ = space.scale Mul.one (valueOr w x) := (space.scaleOne _).flipped
        _ = space.scale (coef fix.terms x) (valueOr w x) := rewrite Map.getInsert Map.empty x Mul.one
        _ = total w fix.terms :=
          (totalSingle w x fix.terms (y apart =>
            rewrite Map.getInsertOther Map.empty x Mul.one y apart then VectorSpace.scaleZeroLeft _)).flipped
        _ = value := balanced fix (List.memAppendRight fix sorted [fix] (Inl byComputing))
      (
        w,
        Both
          (e member => balanced e (List.memAppendLeft e sorted [fix] (List.memPermElim equations sorted back e member)))
          atX
      )

theorem givenFoldNonzero ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (known: Map v d)
    (acc: LinearEquation v k d) (entries: List (v, k))
    (nonzero: NonzeroTerms acc)
    (entriesNonzero: ∀ (x: v) (c: k) => (x, c) ∈ entries → c ≠ Add.zero):
    NonzeroTerms (Map.Spec.foldLeft (givenStep known) acc entries) :=
  match entries with
    | [] => nonzero
    | [(y, c), ..rest] =>
      let restNonzero: ∀ (x: v) (c': k) => (x, c') ∈ rest → c' ≠ Add.zero := x c' member =>
        entriesNonzero x c' (Inr member)
      match g: known.get y with
        | Some value =>
          givenFoldNonzero known { acc | constant = acc.constant - space.scale c value } rest nonzero restNonzero
        | None =>
          givenFoldNonzero known
            { acc | terms = acc.terms.insert y c }
            rest
            (x c' got =>
              match Map.getInsertCases acc.terms y c x c' got with
                | Inl (Both _ same) => rewrite same then entriesNonzero y c (Inl byComputing)
                | Inr old => nonzero x c' old)
            restNonzero

theorem givenNonzero ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (e: LinearEquation v k d) (known: Map v d)
    (nonzero: NonzeroTerms e):
    NonzeroTerms (e.given known) :=
  let start: LinearEquation v k d := { terms = Map.empty, constant = e.constant }
  rewrite Map.foldLeftToList (givenStep known) start e.terms then
    givenFoldNonzero known start e.terms.toList (x c got => Void.impossible (Option.noneNotSome _ got)) (x c member =>
      nonzero x c ((Map.memToList e.terms x c).forward member))

--| With `known` put in, as the system's propagator does: a variable neither known nor solved is
--| free in the equations themselves.
theorem Linear.givenSolveFree ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d))
    (nonzero: ∀ (e ∈ equations) => NonzeroTerms e) (known values: Map v d)
    (solved: Aoc.Common.Linear.solve (equations.map (.given known)) = Some values) (x: v)
    (unknown: known.get x = None)
    (missing: values.get x = None) (value: d):
    ∃ (a: Map v d) => (∀ (e ∈ equations) => Balanced a e) ∧ valueOr a x = value :=
  let givenNonzeroAll: ∀ (e ∈ equations.map (.given known)) => NonzeroTerms e := e member =>
    let (original, inEquations, made) := List.memMapElim (.given known) e equations member
    rewrite <- made then givenNonzero original known (nonzero original inEquations)
  let (w, Both balanced atX) :=
    Linear.solveFree (equations.map (.given known)) givenNonzeroAll values solved x missing value
  let (_, lifted) := givenLift equations known w balanced
  (known.union w, Both lifted (rewrite Map.getUnion known x w, unknown then atX))

theorem fromTermsNonzero ∀ [auto ordV: Ord v] [auto field: Field k] (terms: List (v, k)) (constant: d):
    NonzeroTerms (LinearEquation.fromTerms terms constant) :=
  x c got =>
    let filtered :=
      Option.filterEqSome _ _ (Eq.trans (Map.getFilter _ x (_ coefficient => coefficient != Add.zero)).flipped got)
    DecEq.neTrue filtered.right

--| Keeping no candidate of a cell leaves it none.
theorem keepNoneEmpty ∀ [auto ordV: Ord v] [auto ordD: Ord d] (y: v) (cell: Cell d) (kept: Set d)
    (keeping: (Keep y Set.empty: Pruning v d).keeps cell = Some kept):
    kept.isEmpty = True :=
  match e: kept.isEmpty with
    | True => e
    | False =>
      let (w, held) := Set.memOfNotEmpty kept e
      let (_, keepsW) := (Pruning.keepsIff (Keep y Set.empty) cell kept w keeping).forward held
      let absent: (Set.empty: Set d).contains w = False := byComputing
      Void.impossible (Bool.falseNotTrue (Eq.trans absent.flipped keepsW))

--| Keeping no candidate of a variable of the store empties it, and writes nothing.
theorem Store.stepKeepNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (y: v) (has: store.Has y):
    (store.step (Keep y Set.empty)).snd = Emptied :=
  let p: Pruning v d := Keep y Set.empty
  match Store.stepShape store p with
    | Inl (_, _, why) =>
      match why with
        | Inl unnumbered => Void.impossible (Store.cellOfHas store y has (Store.cellUnnumbered store y unnumbered))
        | Inr (number, n, Inl none) =>
          let cellIs := Store.cellOf store y number n
          match c: store.cells.getOr number Absent with
            | Absent => Void.impossible (Store.cellOfHas store y has (Eq.trans cellIs c))
        | Inr (number, n, Inr (kept, before, k, e, old, sameSize)) =>
          Void.impossible (Bool.falseNotTrue (Eq.trans e.flipped (keepNoneEmpty y _ kept k)))
    | Inr (Inl (emptied, _)) => emptied
    | Inr (Inr (_, number, kept, _, k, e, _)) =>
      Void.impossible (Bool.falseNotTrue (Eq.trans e.flipped (keepNoneEmpty y _ kept k)))

--| The prunings `[Keep y ∅]` fail, naming `y`, when `y` is one of the store's.
theorem Store.applyAllKeepNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (y: v) (has: store.Has y):
    store.applyAll [Keep y Set.empty] = Err y :=
  let emptied := Store.stepKeepNone store y has
  match s: store.step (Keep y Set.empty) with | (next, Emptied) => byComputing

--| When the system's propagator ran and its result left a variable of its scope unsettled, the
--| equations leave that variable free. It wasn't settled before the run, since runs keep settled
--| variables settled, so it wasn't put in; and elimination didn't solve it, or the run would have
--| settled it. And the run didn't fail, so elimination found a solution.
theorem Constraint.linearSystemFree ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d))
    (nonzero: ∀ (e ∈ equations) => NonzeroTerms e) (p: Propagator v d)
    (inPropagators: p ∈ (Constraint.linearSystem equations).propagators)
    (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v)
    (applied: s.applyAll (p.run s changed) = Ok (next, narrowed))
    (wf: Store.WellFormed v d s)
    (declared: ∀ (y ∈ (Constraint.linearSystem equations).scope) => s.Has y) (x: v)
    (inScope: x ∈ (Constraint.linearSystem equations).scope)
    (unsettled: ¬next.Settled x) (wanted: d):
    ∃ (a: Map v d) => (∀ (e ∈ equations) => Balanced a e) ∧ valueOr a x = wanted :=
  let (_, keeps) := Store.applyAllCounted s next _ narrowed wf applied
  match inPropagators with
    | Inl same =>
      rewrite <- same at applied then
        let known := s.settled (Constraint.linearSystem equations).scope
        match sv: Aoc.Common.Linear.solve (equations.map (.given known)) with
          | Some values =>
            let unknown: known.get x = None := match g: known.get x with
              | None => byComputing
              | Some w =>
                let (_, reads) := settledGet s (Constraint.linearSystem equations).scope x w g
                Void.impossible (unsettled (keeps x (Store.valueSettled s x w reads)))
            let missing: values.get x = None := match h: values.get x with
              | None => byComputing
              | Some w =>
                let listed: Keep x (Set.singleton w) ∈ values.toList.map ((variable, value) =>
                  Keep variable (Set.singleton value)) :=
                  List.memMapIntro values.toList (x, w) ((Map.memToList values x w).backward h) ((variable, value) =>
                    Keep variable (Set.singleton value))
                Void.impossible
                  (unsettled (Store.applyAllKeep s next _ narrowed x w (declared x inScope) listed applied))
            Linear.givenSolveFree equations nonzero known values sv x unknown missing wanted
          | None =>
            match sc: (Constraint.linearSystem equations).scope with
              | [y, ..rest] =>
                let yIn: s.Has y := declared y (Inl byComputing)
                let failed: s.applyAll [Keep y Set.empty] = Err y := Store.applyAllKeepNone s y yIn
                Void.impossible (Result.errNotOk (Eq.trans failed.flipped applied))
    | Inr nothing => Void.impossible nothing

--| The system's propagator succeeds only where the equations, with the store's settled values put
--| in, have a solution: otherwise it empties the first variable of its scope.
theorem Constraint.linearSystemRan ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)) (p: Propagator v d)
    (inPropagators: p ∈ (Constraint.linearSystem equations).propagators)
    (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v)
    (applied: s.applyAll (p.run s changed) = Ok (next, narrowed))
    (declared: ∀ (y ∈ (Constraint.linearSystem equations).scope) => s.Has y) (x: v)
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
                let failed: s.applyAll [Keep y Set.empty] = Err y :=
                  Store.applyAllKeepNone s y (declared y (Inl byComputing))
                Void.impossible (Result.errNotOk (Eq.trans failed.flipped applied))
    | Inr nothing => Void.impossible nothing
