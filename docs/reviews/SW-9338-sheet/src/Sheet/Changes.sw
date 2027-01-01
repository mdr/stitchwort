-- What is proved about changing a cell: only what depends on it changes.
-- This holds in sheets with circles too, so an outcome is first shown not to
-- depend on the order of the work: a cell is a circle's or depends on one
-- exactly when it isn't grounded.
namespace Sheet.Changes
import Sheet (..)
import Sheet.Circles (Uses, Waiting)
import Sheet.Proofs (stillThere, valueClean, valueOfUses)
import Sheet.Work (Work, removeSmaller)
import Std (Eq, List, Map, Option)

--| The value of `from` is made from `to`, directly or not.
type DependsOn (sheet: Sheet): (from to: Cell) → Prop =
  | Directly (from to: Cell) (uses: Uses sheet from to): DependsOn sheet from to
  | Through
      (from middle to: Cell)
      (uses: Uses sheet from middle)
      (more: DependsOn sheet middle to): DependsOn sheet from to

--| All that `cell` is made from, traced back, ends at blanks and constants.
type Grounded (sheet: Sheet): (cell: Cell) → Prop =
  | Nothing (cell: Cell) (blank: sheet.formulas.get cell = None): Grounded sheet cell
  | Made
      (cell: Cell)
      (formula: Formula)
      (given: sheet.formulas.get cell = Some formula)
      (each: ∀ (use ∈ formula.uses) => Grounded sheet use): Grounded sheet cell

theorem dependsOnward ∀ [sheet: Sheet] [from middle to: Cell]
    (way: DependsOn sheet from middle)
    (uses: Uses sheet middle to):
    DependsOn sheet from to :=
  match way with
    | Directly _ _ first => Through _ _ _ first (Directly _ _ uses)
    | Through _ _ _ first more => Through _ _ _ first (dependsOnward more uses)

theorem usesGrounded ∀ [sheet: Sheet] [cell use: Cell]
    (grounded: Grounded sheet cell)
    (uses: Uses sheet cell use):
    Grounded sheet use :=
  let (formula, given, member) := uses
  match grounded with
    | Nothing _ blank => (match blank.flipped.trans given with | ())
    | Made _ own has each =>
      let same: own = formula := Option.someInjective (has.flipped.trans given)
      each use (rewrite same then member)

--| A grounded cell isn't made from itself.
theorem groundedNotCircular ∀ [sheet: Sheet] [cell: Cell]
    (grounded: Grounded sheet cell)
    (circle: DependsOn sheet cell cell):
    Void :=
  match grounded with
    | Nothing _ blank =>
      (match circle with
        | Directly _ _ (_, given, _) | Through _ _ _ (_, given, _) _ =>
          match blank.flipped.trans given with
            | ())
    | Made _ own has each =>
      match circle with
        | Directly _ _ (formula, given, member) =>
          let same: own = formula := Option.someInjective (has.flipped.trans given)
          groundedNotCircular (each cell (rewrite same then member)) circle
        | Through _ middle _ (formula, given, member) more =>
          let same: own = formula := Option.someInjective (has.flipped.trans given)
          groundedNotCircular (each middle (rewrite same then member)) (dependsOnward more (formula, given, member))

--| What waits for `cell` depends on it.
theorem waitingDepends ∀ (sheet: Sheet) (cell: Cell) (path: List Cell)
    (waiting: Waiting sheet cell path) (user: Cell)
    (onPath: user ∈ path):
    DependsOn sheet user cell :=
  match path with
    | [first, ..more] =>
      match onPath with
        | Inl same => rewrite same.flipped then Directly _ _ waiting.left
        | Inr later => dependsOnward (waitingDepends sheet first more waiting.right user later) waiting.left

def Known (sheet: Sheet) (work: Work) (cell: Cell): Prop := cell ∈ work.outcomes ∨ sheet.formulas.get cell = None

--| A cell that isn't grounded is `Circular`; a grounded one holds what its
--| formula gives on what the cells it uses hold.
def Settled (sheet: Sheet) (work: Work) (cell: Cell) (outcome: Outcome): Prop :=
  (outcome = Err Circular ∧ ¬Grounded sheet cell)
    ∨ (∃ (formula: Formula) => sheet.formulas.get cell = Some formula
      ∧ Grounded sheet cell
      ∧ (∀ (use ∈ formula.uses) => Known sheet work use)
      ∧ outcome = formula.value work.read
      ∧ outcome ≠ Err Circular)

def AllSettled (sheet: Sheet) (work: Work): Prop :=
  ∀ (cell: Cell) (outcome: Outcome) => work.outcomes.get cell = Some outcome → Settled sheet work cell outcome

type Progress (sheet: Sheet) (rest: Map Cell Formula) (path: List Cell) (before after: Work)
    (asked: List Cell): Prop = {
  settled: AllSettled sheet after,
  grows: ∀ (cell: Cell) (outcome: Outcome) => before.outcomes.get cell = Some outcome
    → after.outcomes.get cell = Some outcome,
  only: ∀ (cell: Cell) => rest.get cell = None → after.outcomes.get cell = before.outcomes.get cell,
  known: ∀ (cell ∈ asked) => Known sheet after cell ∨ cell ∈ path
}

theorem knownStays ∀ (sheet: Sheet) (before after: Work) (cell: Cell)
    (grows: ∀ (other: Cell) (outcome: Outcome) => before.outcomes.get other = Some outcome
      → after.outcomes.get other = Some outcome)
    (known: Known sheet before cell):
    Known sheet after cell :=
  match known with
    | Inl worked =>
      let (outcome, found) := Map.getOfContains before.outcomes cell worked
      Inl (Map.containsOfGet after.outcomes cell outcome (grows cell outcome found))
    | Inr blank => Inr blank

--| A use that stops a cell isn't grounded.
theorem stuckNotGrounded ∀ (sheet: Sheet) (work: Work) (path: List Cell) (cell use: Cell)
    (uses: Uses sheet cell use)
    (settled: AllSettled sheet work)
    (waiting: Waiting sheet cell path)
    (known: Known sheet work use ∨ use ∈ [cell, ..path]) (stuck: work.stuckOn sheet use):
    ¬Grounded sheet use :=
  match found: work.outcomes.get use with
    | Some outcome =>
      match settled use outcome found with
        | Inl (_, not) => not
        | Inr (_, _, _, _, _, clean) => (clean stuck.read).impossible
    | None => grounded =>
      match known with
        | Inl (Inl worked) => arithmetic
        | Inl (Inr blank) => (match (Map.contains.eq.none sheet.formulas use blank).flipped.trans stuck with | ())
        | Inr (Inl same) => groundedNotCircular grounded (rewrite same at uses then Directly _ _ uses)
        | Inr (Inr waits) =>
          groundedNotCircular grounded (dependsOnward (waitingDepends sheet cell path waiting use waits) uses)

theorem freeClean ∀ (sheet: Sheet) (work: Work) (use: Cell)
    (free: work.stuckOn sheet use = False)
    (settled: AllSettled sheet work):
    Known sheet work use ∧ Grounded sheet use ∧ work.read use ≠ Err Circular :=
  match found: work.outcomes.get use with
    | Some outcome =>
      match settled use outcome found with
        | Inl (circular, _) => (free.read circular).impossible
        | Inr (_, _, grounded, _, _, clean) => (Inl byComputing, grounded, clean)
    | None =>
      let blank: sheet.formulas.get use = None :=
        Map.getNoneOfNotMem sheet.formulas use (held => match free.flipped.trans held with | ())
      (Inr blank, Nothing _ blank, cases)

theorem settleSettled ∀ (sheet: Sheet) (work: Work) (path: List Cell) (cell: Cell) (formula: Formula)
    (given: sheet.formulas.get cell = Some formula)
    (fresh: work.outcomes.get cell = None)
    (settled: AllSettled sheet work)
    (waiting: Waiting sheet cell path)
    (known: ∀ (use ∈ formula.uses) => Known sheet work use ∨ use ∈ [cell, ..path]):
    AllSettled sheet (work.settle sheet cell formula) :=
  let after := work.settle sheet cell formula
  let grows: ∀ (other: Cell) (outcome: Outcome) => work.outcomes.get other = Some outcome
    → after.outcomes.get other = Some outcome :=
    other outcome found =>
      let apart: other ≠ cell := same => match (rewrite same at found then fresh.flipped.trans found) with | ()
      (Map.getInsertOther _ _ _ apart work.outcomes).trans found
  let stays: ∀ (use: Cell) => Known sheet work use → Known sheet after use := use =>
    knownStays sheet work after use grows
  let still: ∀ (formula: Formula) => (∀ (use ∈ formula.uses) => Known sheet work use)
    → formula.value work.read = formula.value after.read :=
    other uses =>
      valueOfUses other work.read after.read (use member =>
        let apart: use ≠ cell := same =>
          match uses use member with
            | Inl worked =>
              let (_, found) := Map.getOfContains work.outcomes use worked
              match (rewrite same at found then fresh.flipped.trans found) with
                | ()
            | Inr blank =>
              match (rewrite same at blank then blank.flipped.trans given) with
                | ()
        (Eq.cong (.getOrElse (Ok Blank)) (Map.getInsertOther _ _ _ apart work.outcomes)).flipped)
  other outcome found =>
    if same: other = cell then
      let here := rewrite same, Map.getInsert at found then found
      rewrite same then
        match stuck: formula.uses.any (work.stuckOn sheet) with
          | True =>
            let (use, member, stops) := (List.anyReads formula.uses (work.stuckOn sheet)).forward stuck
            let uses: Uses sheet cell use := (formula, given, member)
            Inl (
              (Option.someInjective here).flipped,
              grounded =>
                stuckNotGrounded sheet work path cell use uses settled waiting
                  (known use member)
                  stops
                  (usesGrounded grounded uses)
            )
          | False =>
            let free := (List.anyReadsFalse formula.uses (work.stuckOn sheet)).forward stuck
            let value := Option.someInjective here
            let all: ∀ (use ∈ formula.uses) => Known sheet work use := use member =>
              (freeClean sheet work use (free use member) settled).left
            Inr (
              formula,
              given,
              Made cell formula given (use member => (freeClean sheet work use (free use member) settled).right.left),
              use member => stays use (all use member),
              value.flipped.trans (still formula all),
              rewrite value.flipped then
                valueClean formula work.read (use member =>
                  (freeClean sheet work use (free use member) settled).right.right)
            )
    let before: work.outcomes.get other = Some outcome :=
      (Map.getInsertOther _ _ _ same work.outcomes).flipped.trans found
    match settled other outcome before with
      | Inl circular => Inl circular
      | Inr (own, has, grounded, known, value, clean) =>
        Inr (own, has, grounded, use member => stays use (known use member), value.trans (still own known), clean)

theorem eachProgress ∀ (sheet: Sheet) (rest: Map Cell Formula) (path: List Cell)
    (step: Work → Cell → Work) (cells: List Cell)
    (each: ∀ (work: Work) (cell ∈ cells) => AllSettled sheet work
      → Progress sheet rest path work (step work cell) [cell]) (work: Work)
    (settled: AllSettled sheet work):
    Progress sheet rest path work (cells.foldLeft work step) cells :=
  match cells with
    | [] => { settled, grows = _ _ same => same, only = _ _ => byComputing, known = _ none => none.impossible }
    | [cell, ..more] =>
      let now := each work cell (Inl byComputing) settled
      let later :=
        eachProgress sheet rest path step more
          (work other member => each work other (Inr member))
          (step work cell)
          now.settled
      {
        settled = later.settled,
        grows = other outcome found => later.grows other outcome (now.grows other outcome found),
        only = other missing => (later.only other missing).trans (now.only other missing),
        known = other member =>
          match member with
            | Inl same =>
              (match now.known other (Inl same) with
                | Inl known => Inl (knownStays sheet (step work cell) _ other later.grows known)
                | Inr onPath => Inr onPath)
            | Inr after => later.known other after
      }

theorem visitProgress ∀ (sheet: Sheet) (work: Work) (rest: Map Cell Formula) (path: List Cell) (cell: Cell)
    (inSheet: ∀ (other: Cell) (formula: Formula) => rest.get other = Some formula
      → sheet.formulas.get other = Some formula)
    (gone: ∀ (other: Cell) => rest.get other = None → other ∈ sheet.formulas → other ∈ path)
    (waiting: Waiting sheet cell path)
    (settled: AllSettled sheet work):
    Progress sheet rest path work (work.visit sheet rest path cell) [cell]
    decreasing rest.size
:=
  let only: ∀ [holds: Cell → Prop] => holds cell → (∀ (other ∈ [cell]) => holds other) := here other member =>
    match member with
      | Inl same => rewrite same.flipped then here
      | Inr none => none.impossible
  rewrite Work.visit.unfold then
    match worked: work.outcomes.contains cell with
      | True => { settled, grows = _ _ same => same, only = _ _ => byComputing, known = only (Inl (Inl worked)) }
      | False =>
        let fresh := Map.getNoneOfNotMem work.outcomes cell (held => match worked.flipped.trans held with | ())
        match found: rest.get cell with
          | Some formula =>
            let less := removeSmaller rest cell formula found
            let given := inSheet cell formula found
            let without := rest.remove cell
            let inner :=
              eachProgress sheet without
                [cell, ..path]
                (work use => work.visit sheet without [cell, ..path] use)
                formula.uses
                (work use member settled =>
                  visitProgress sheet work without
                    [cell, ..path]
                    use
                    (other formula has => inSheet other formula (stillThere rest cell other formula has))
                    (other missing held =>
                      if same: other = cell then Inl same.flipped
                      Inr (gone other ((Map.getRemoveOther rest _ _ same).flipped.trans missing) held))
                    ((formula, given, member), waiting)
                    settled
                    [decreasing := less])
                work
                settled
            let before := formula.uses.foldLeft work (work use => work.visit sheet without [cell, ..path] use)
            let absent: before.outcomes.get cell = None := (inner.only cell (Map.getRemove rest cell)).trans fresh
            {
              settled = settleSettled sheet before path cell formula given absent inner.settled waiting inner.known,
              grows = other outcome has =>
                let apart: other ≠ cell := same => match (rewrite same at has then fresh.flipped.trans has) with | ()
                (Map.getInsertOther _ _ _ apart before.outcomes).trans (inner.grows other outcome has),
              only = other missing =>
                let apart: other ≠ cell := same =>
                  match (rewrite same at missing then missing.flipped.trans found) with | ()
                (Map.getInsertOther _ _ _ apart before.outcomes).trans
                  (inner.only other ((Map.getRemoveOther rest _ _ apart).trans missing)),
              known = only (Inl (Inl (Map.containsInsertSame _ cell _)))
            }
          | None =>
            match given: sheet.formulas.contains cell with
              | True => {
                settled,
                grows = _ _ same => same,
                only = _ _ => byComputing,
                known = only (Inr (gone cell found given))
              }
              | False => {
                settled,
                grows = _ _ same => same,
                only = _ _ => byComputing,
                known = only
                  (Inl
                    (Inr (Map.getNoneOfNotMem sheet.formulas cell (held => match given.flipped.trans held with | ()))))
              }

theorem ofProgress ∀ (sheet: Sheet):
    Progress sheet sheet.formulas [] Work.nothing (Work.of sheet) sheet.formulas.keys :=
  eachProgress sheet sheet.formulas []
    (work cell => work.visit sheet sheet.formulas [] cell)
    sheet.formulas.keys
    (work cell member settled =>
      visitProgress sheet work sheet.formulas [] cell
        (_ _ same => same)
        (other missing held => match (Map.contains.eq.none sheet.formulas other missing).flipped.trans held with | ())
        byComputing
        settled)
    Work.nothing
    (cell outcome found => match found with | ())

--| A cell of the sheet has an outcome, which is settled.
theorem ofSettled ∀ (sheet: Sheet) (cell: Cell) (formula: Formula)
    (given: sheet.formulas.get cell = Some formula):
    Settled sheet (Work.of sheet) cell ((Work.of sheet).read cell) :=
  let whole := ofProgress sheet
  match whole.known cell
    ((Map.memKeys sheet.formulas cell).backward (Map.containsOfGet sheet.formulas cell formula given)) with
    | Inl (Inl worked) =>
      let (outcome, found) := Map.getOfContains (Work.of sheet).outcomes cell worked
      let reads: (Work.of sheet).read cell = outcome := Eq.cong (.getOrElse (Ok Blank)) found
      rewrite reads then whole.settled cell outcome found
    | Inl (Inr blank) => (match blank.flipped.trans given with | ())
    | Inr none => none.impossible

theorem ofBlank ∀ (sheet: Sheet) (cell: Cell)
    (blank: sheet.formulas.get cell = None):
    (Work.of sheet).read cell = Ok Blank :=
  let absent: (Work.of sheet).outcomes.get cell = None := (ofProgress sheet).only cell blank
  Eq.cong (.getOrElse (Ok Blank)) absent

--| The sheets have the same formulas, but for the cell `changed`.
def SameBut (changed: Cell) (sheet other: Sheet): Prop :=
  ∀ (cell: Cell) => cell ≠ changed → sheet.formulas.get cell = other.formulas.get cell

theorem dependsSame ∀ [changed: Cell] [sheet other: Sheet]
    (same: SameBut changed sheet other) [cell: Cell]
    (apart: cell ≠ changed)
    (way: DependsOn sheet cell changed):
    DependsOn other cell changed :=
  match way with
    | Directly _ _ (formula, given, member) => Directly _ _ (formula, (same cell apart).flipped.trans given, member)
    | Through _ middle _ (formula, given, member) more =>
      let uses: Uses other cell middle := (formula, (same cell apart).flipped.trans given, member)
      if here: middle = changed then rewrite here at uses then Directly _ _ uses
      Through _ _ _ uses (dependsSame same here more)

theorem groundedSame ∀ [changed: Cell] [sheet other: Sheet]
    (same: SameBut changed sheet other) [cell: Cell]
    (apart: cell ≠ changed)
    (free: ¬DependsOn sheet cell changed)
    (grounded: Grounded sheet cell):
    Grounded other cell :=
  match grounded with
    | Nothing _ blank => Nothing _ ((same cell apart).flipped.trans blank)
    | Made _ own given each => Made _ own ((same cell apart).flipped.trans given) (use member =>
      let uses: Uses sheet cell use := (own, given, member)
      groundedSame same
        (here => free (rewrite here at uses then Directly _ _ uses))
        (way => free (Through _ _ _ uses way))
        (each use member))

--| A grounded cell holds what its formula gives.
theorem groundedValue ∀ (sheet: Sheet) (cell: Cell) (formula: Formula)
    (given: sheet.formulas.get cell = Some formula)
    (grounded: Grounded sheet cell):
    (Work.of sheet).read cell = formula.value (Work.of sheet).read :=
  match ofSettled sheet cell formula given with
    | Inl (_, not) => (not grounded).impossible
    | Inr (own, has, _, _, value, _) =>
      let same: own = formula := Option.someInjective (has.flipped.trans given)
      rewrite same at value then value

theorem readSame ∀ [changed: Cell] [sheet other: Sheet]
    (same: SameBut changed sheet other) [cell: Cell]
    (apart: cell ≠ changed)
    (free: ¬DependsOn sheet cell changed)
    (grounded: Grounded sheet cell):
    (Work.of other).read cell = (Work.of sheet).read cell :=
  match grounded with
    | Nothing _ blank =>
      (ofBlank other cell ((same cell apart).flipped.trans blank)).trans (ofBlank sheet cell blank).flipped
    | Made _ own given each =>
      let uses := valueOfUses own (Work.of other).read (Work.of sheet).read (use member =>
        let uses: Uses sheet cell use := (own, given, member)
        readSame same
          (here => free (rewrite here at uses then Directly _ _ uses))
          (way => free (Through _ _ _ uses way))
          (each use member))
      let after :=
        groundedValue other cell own ((same cell apart).flipped.trans given) (groundedSame same apart free grounded)
      after.trans (uses.trans (groundedValue sheet cell own given grounded).flipped)

--| Changing a cell leaves the value of every cell that doesn't depend on it.
theorem onlyDependants ∀ (sheet: Sheet) (changed: Cell) (formula: Formula) (cell: Cell)
    (apart: cell ≠ changed)
    (free: ¬DependsOn sheet cell changed):
    (Work.of (sheet.put changed formula)).read cell = (Work.of sheet).read cell :=
  let other := sheet.put changed formula
  let same: SameBut changed sheet other := cell apart => (Map.getInsertOther _ _ _ apart sheet.formulas).flipped
  let back: SameBut changed other sheet := cell apart => (same cell apart).flipped
  match given: sheet.formulas.get cell with
    | None => readSame same apart free (Nothing _ given)
    | Some own =>
      match ofSettled sheet cell own given with
        | Inr (_, _, grounded, _) => readSame same apart free grounded
        | Inl (circular, not) =>
          match ofSettled other cell own ((same cell apart).flipped.trans given) with
            | Inl (alsoCircular, _) => alsoCircular.trans circular.flipped
            | Inr (_, _, grounded, _) =>
              (not (groundedSame back apart (way => free (dependsSame back apart way)) grounded)).impossible
