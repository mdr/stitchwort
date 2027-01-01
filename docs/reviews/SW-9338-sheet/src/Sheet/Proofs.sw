-- What is proved about working a sheet out.
namespace Sheet.Proofs
import Sheet (..)
import Sheet.Work (Work, removeSmaller)
import Std (Eq, List, Map, Nat, Option, Result)

theorem traverseSame ∀ (cells: List Cell) (read other: Cell → Outcome)
    (same: ∀ (cell ∈ cells) => read cell = other cell):
    Result.traverse cells read = Result.traverse cells other :=
  match cells with
    | [] => byComputing
    | [cell, ..rest] =>
      rewrite Result.traverseCons,
          Result.traverseCons,
          same cell (Inl byComputing),
          traverseSame rest read other (use member => same use (Inr member))

--| A formula's value depends on the cells it uses and on nothing else.
theorem valueOfUses ∀ (formula: Formula) (read other: Cell → Outcome)
    (same: ∀ (use ∈ formula.uses) => read use = other use):
    formula.value read = formula.value other :=
  match formula with
    | Number _ | Words _ => byComputing
    | Ref cell => same cell (Inl byComputing)
    | Negate inner => rewrite valueOfUses inner read other same
    | Binary operator left right =>
      rewrite valueOfUses left read other (use member => same use (List.memAppendLeft use left.uses right.uses member)),
          valueOfUses right read other (use member => same use (List.memAppendRight use left.uses right.uses member))
    | If condition yes no =>
      let inCondition := valueOfUses condition read other (use member => same use (List.memAppendLeft _ _ _ member))
      let inYes := valueOfUses yes read other (use member =>
        same use (List.memAppendRight _ _ _ (List.memAppendLeft _ _ _ member)))
      let inNo := valueOfUses no read other (use member =>
        same use (List.memAppendRight _ _ _ (List.memAppendRight _ _ _ member)))
      rewrite inCondition, inYes, inNo
    | Summarise summary range => rewrite traverseSame range.cells read other same
    | Round inner places =>
      let inInner := valueOfUses inner read other (use member => same use (List.memAppendLeft _ _ _ member))
      let inPlaces := valueOfUses places read other (use member => same use (List.memAppendRight _ _ _ member))
      rewrite inInner, inPlaces

theorem flatMapClean ∀ (outcome: Result a Problem) (next: a → Result b Problem)
    (first: outcome ≠ Err Circular)
    (second: ∀ (value: a) => next value ≠ Err Circular):
    outcome.flatMap next ≠ Err Circular :=
  match outcome with
    | Ok value => second value
    | Err problem => circular => first (rewrite (cases: problem = Circular))

theorem mapClean ∀ (outcome: Result a Problem) (f: a → b)
    (first: outcome ≠ Err Circular):
    outcome.map f ≠ Err Circular :=
  match outcome with
    | Ok value => cases
    | Err problem => circular => first (rewrite (cases: problem = Circular))

theorem traverseClean ∀ (items: List a) (f: a → Result b Problem)
    (clean: ∀ (item ∈ items) => f item ≠ Err Circular):
    Result.traverse items f ≠ Err Circular :=
  match items with
    | [] => cases
    | [item, ..rest] =>
      rewrite Result.traverseCons then
        flatMapClean _ _ (clean item (Inl byComputing)) (first =>
          mapClean _ _ (traverseClean rest f (other member => clean other (Inr member))))

theorem numberClean ∀ (value: Value): value.number ≠ Err Circular := cases value

theorem testClean ∀ (value: Value): value.test ≠ Err Circular := cases value

theorem compareClean ∀ (left right: Value): left.compare right ≠ Err Circular := cases left, right

theorem applyClean ∀ (operator: Operator) (left right: Value): operator.apply left right ≠ Err Circular :=
  match operator with
    | Plus | Minus | Times | DividedBy =>
      flatMapClean _ _ (numberClean left) (a => flatMapClean _ _ (numberClean right) (b => cases))
    | Equals | Differs | Below | AtMost | Above | AtLeast => mapClean _ _ (compareClean left right)

theorem summaryClean ∀ (summary: Summary) (values: List Value): summary.of values ≠ Err Circular :=
  flatMapClean _ _ (traverseClean _ Value.number (value member => numberClean value)) (numbers => cases)

theorem placesClean ∀ (value: Value): value.places ≠ Err Circular := flatMapClean _ _ (numberClean value) (number =>
  match number.den == 1 && number.num >= 0 with
    | True => cases
    | False => cases)

--| Only a cell in a circle can make a formula circular.
theorem valueClean ∀ (formula: Formula) (read: Cell → Outcome)
    (clean: ∀ (use ∈ formula.uses) => read use ≠ Err Circular):
    formula.value read ≠ Err Circular :=
  match formula with
    | Number _ | Words _ => cases
    | Ref cell => clean cell (Inl byComputing)
    | Negate inner =>
      flatMapClean _ _ (valueClean inner read clean) (value => flatMapClean _ _ (numberClean value) (number => cases))
    | Binary operator left right =>
      flatMapClean _ _ (valueClean left read (use member => clean use (List.memAppendLeft _ _ _ member))) (a =>
        flatMapClean _ _ (valueClean right read (use member => clean use (List.memAppendRight _ _ _ member))) (b =>
          applyClean operator a b))
    | If condition yes no =>
      let inCondition := valueClean condition read (use member => clean use (List.memAppendLeft _ _ _ member))
      let inYes :=
        valueClean yes read (use member => clean use (List.memAppendRight _ _ _ (List.memAppendLeft _ _ _ member)))
      let inNo :=
        valueClean no read (use member => clean use (List.memAppendRight _ _ _ (List.memAppendRight _ _ _ member)))
      flatMapClean _ _ inCondition (value => flatMapClean _ _ (testClean value) (holds => cases holds))
    | Summarise summary range =>
      flatMapClean _ _ (traverseClean range.cells read clean) (values => summaryClean summary values)
    | Round inner places =>
      let inInner := valueClean inner read (use member => clean use (List.memAppendLeft _ _ _ member))
      let inPlaces := valueClean places read (use member => clean use (List.memAppendRight _ _ _ member))
      flatMapClean _ _ inInner (value =>
        flatMapClean _ _ (numberClean value) (number =>
          flatMapClean _ _ inPlaces (width => flatMapClean _ _ (placesClean width) (count => cases))))

--| `cell` will not change any more: it is worked out, or blank for good.
def Fixed (sheet: Sheet) (work: Work) (cell: Cell): Prop := cell ∈ work.outcomes ∨ sheet.formulas.get cell = None

--| A cell of the sheet holds `outcome`, which is what its formula gives on
--| the outcomes there are, and the cells it uses are fixed.
type Agrees (sheet: Sheet) (work: Work) (outcome: Outcome) (formula: Formula): Prop = {
  fixes: ∀ (use ∈ formula.uses) => Fixed sheet work use,
  given: outcome = formula.value work.read,
  clean: outcome ≠ Err Circular
}

--| So it is for every cell that is worked out.
def AllAgree (sheet: Sheet) (work: Work): Prop :=
  ∀ (cell: Cell) (outcome: Outcome) => work.outcomes.get cell = Some outcome
    → (∃ (formula: Formula) => sheet.formulas.get cell = Some formula ∧ Agrees sheet work outcome formula)

theorem fixedStays ∀ (sheet: Sheet) (before after: Work) (cell: Cell)
    (grows: ∀ (other: Cell) (outcome: Outcome) => before.outcomes.get other = Some outcome
      → after.outcomes.get other = Some outcome)
    (fixed: Fixed sheet before cell):
    Fixed sheet after cell :=
  match fixed with
    | Inl worked =>
      let (outcome, found) := Map.getOfContains before.outcomes cell worked
      Inl (Map.containsOfGet after.outcomes cell outcome (grows cell outcome found))
    | Inr blank => Inr blank

theorem notStuck ∀ (sheet: Sheet) (work: Work)
    (agrees: AllAgree sheet work) (cell: Cell)
    (fixed: Fixed sheet work cell):
    work.stuckOn sheet cell = False ∧ work.read cell ≠ Err Circular :=
  match found: work.outcomes.get cell with
    | Some outcome =>
      let (_, _, agreed) := agrees cell outcome found
      (agreed.clean, agreed.clean)
    | None =>
      match fixed with
        | Inl worked => arithmetic
        | Inr blank => (Map.contains.eq.none sheet.formulas cell blank, cases)

--| Settling a cell leaves what every fixed cell holds as it was.
theorem settleReads ∀ (sheet: Sheet) (work: Work) (cell use: Cell) (formula: Formula)
    (given: sheet.formulas.get cell = Some formula)
    (fresh: work.outcomes.get cell = None)
    (fixed: Fixed sheet work use):
    (work.settle sheet cell formula).read use = work.read use :=
  let other: use ≠ cell := same =>
    rewrite same at fixed then
      match fixed with
        | Inl worked =>
          let (_, found) := Map.getOfContains work.outcomes cell worked
          match fresh.flipped.trans found with
            | ()
        | Inr blank =>
          match given.flipped.trans blank with
            | ()
  Eq.cong (.getOrElse (Ok Blank)) (Map.getInsertOther work.outcomes _ _ _ other)

theorem settleAgrees ∀ (sheet: Sheet) (work: Work) (cell: Cell) (formula: Formula)
    (given: sheet.formulas.get cell = Some formula)
    (fresh: work.outcomes.get cell = None)
    (agrees: AllAgree sheet work)
    (fixed: ∀ (use ∈ formula.uses) => Fixed sheet work use):
    AllAgree sheet (work.settle sheet cell formula) :=
  let after := work.settle sheet cell formula
  let grows: ∀ (other: Cell) (outcome: Outcome) => work.outcomes.get other = Some outcome
    → after.outcomes.get other = Some outcome :=
    other outcome found =>
      let apart: other ≠ cell := same => match (rewrite same at found then fresh.flipped.trans found) with | ()
      (Map.getInsertOther work.outcomes _ _ _ apart).trans found
  let still: ∀ (formula: Formula) => (∀ (use ∈ formula.uses) => Fixed sheet work use)
    → formula.value work.read = formula.value after.read :=
    other uses =>
      valueOfUses other work.read after.read (use member =>
        (settleReads sheet work cell use formula given fresh (uses use member)).flipped)
  other outcome found =>
    let stays: ∀ (use: Cell) => Fixed sheet work use → Fixed sheet after use := use =>
      fixedStays sheet work after use grows
    if same: other = cell then
      let here := rewrite same, Map.getInsert at found then found
      let free: formula.uses.any (work.stuckOn sheet) = False :=
        (List.anyReadsFalse formula.uses (work.stuckOn sheet)).backward (use member =>
          (notStuck sheet work agrees use (fixed use member)).left)
      let value: formula.value work.read = outcome := rewrite free at here then Option.someInjective here
      (
        formula,
        rewrite same then given,
        {
          fixes = use member => stays use (fixed use member),
          given = value.flipped.trans (still formula fixed),
          clean = rewrite value.flipped then
            valueClean formula work.read (use member => (notStuck sheet work agrees use (fixed use member)).right)
        }
      )
    let before: work.outcomes.get other = Some outcome :=
      (Map.getInsertOther work.outcomes _ _ _ same).flipped.trans found
    let (formula, has, agreed) := agrees other outcome before
    (
      formula,
      has,
      {
        fixes = use member => stays use (agreed.fixes use member),
        given = agreed.given.trans (still formula agreed.fixes),
        clean = agreed.clean
      }
    )

theorem fixedOne ∀ (sheet: Sheet) (work: Work) (cell: Cell)
    (fixed: Fixed sheet work cell) (other: Cell)
    (asked: other ∈ [cell]):
    Fixed sheet work other :=
  match asked with
    | Inl same => rewrite same.flipped then fixed
    | Inr none => none.impossible

--| What a stretch of the work does, as long as no circle is met: it adds
--| outcomes for cells in `rest` and changes none, and fixes the cells `asked` for.
type Progress (sheet: Sheet) (rest: Map Cell Formula) (before after: Work) (asked: List Cell): Prop = {
  agrees: after.circles = [] → AllAgree sheet after,
  clean: after.circles = [] → before.circles = [],
  grows: ∀ (cell: Cell) (outcome: Outcome) => before.outcomes.get cell = Some outcome
    → after.outcomes.get cell = Some outcome,
  only: ∀ (cell: Cell) => rest.get cell = None → after.outcomes.get cell = before.outcomes.get cell,
  fixes: after.circles = [] → (∀ (cell ∈ asked) => Fixed sheet after cell)
}

theorem eachProgress ∀ (sheet: Sheet) (rest: Map Cell Formula) (step: Work → Cell → Work)
    (each: ∀ (work: Work) (cell: Cell) => (work.circles = [] → AllAgree sheet work)
      → Progress sheet rest work (step work cell) [cell])
    (cells: List Cell) (work: Work)
    (agrees: work.circles = [] → AllAgree sheet work):
    Progress sheet rest work (cells.foldLeft work step) cells :=
  match cells with
    | [] => {
      agrees,
      clean = same => same,
      grows = _ _ same => same,
      only = _ _ => byComputing,
      fixes = _ _ none => none.impossible
    }
    | [cell, ..others] =>
      let now := each work cell agrees
      let later := eachProgress sheet rest step each others (step work cell) now.agrees
      {
        agrees = later.agrees,
        clean = none => now.clean (later.clean none),
        grows = other outcome found => later.grows other outcome (now.grows other outcome found),
        only = other missing => (later.only other missing).trans (now.only other missing),
        fixes = none other member =>
          match member with
            | Inl same =>
              fixedStays sheet (step work cell) _ other later.grows (now.fixes (later.clean none) other (Inl same))
            | Inr after => later.fixes none other after
      }

--| What is left in a map without one of its keys was there before.
theorem stillThere ∀ [value: Type] (map: Map Cell value) (cell other: Cell) (held: value)
    (found: (map.remove cell).get other = Some held):
    map.get other = Some held :=
  if same: other = cell then match (rewrite same at found then (Map.getRemove map cell).flipped.trans found) with | ()
  (Map.getRemoveOther map _ _ same).flipped.trans found

theorem visitProgress ∀ (sheet: Sheet) (work: Work) (rest: Map Cell Formula) (path: List Cell) (cell: Cell)
    (inSheet: ∀ (other: Cell) (formula: Formula) => rest.get other = Some formula
      → sheet.formulas.get other = Some formula)
    (agrees: work.circles = [] → AllAgree sheet work):
    Progress sheet rest work (work.visit sheet rest path cell) [cell]
    decreasing rest.size
:=
  rewrite Work.visit.unfold then
    match worked: work.outcomes.contains cell with
      | True => {
        agrees,
        clean = same => same,
        grows = _ _ same => same,
        only = _ _ => byComputing,
        fixes = _ => fixedOne sheet work cell (Inl worked)
      }
      | False =>
        let fresh := Map.getNoneOfNotMem work.outcomes cell (held => match worked.flipped.trans held with | ())
        match found: rest.get cell with
          | Some formula =>
            let less := removeSmaller rest cell formula found
            let without := rest.remove cell
            let inner :=
              eachProgress sheet without
                (work use => work.visit sheet without [cell, ..path] use)
                (work use agrees =>
                  visitProgress sheet work without
                    [cell, ..path]
                    use
                    (other formula has => inSheet other formula (stillThere rest cell other formula has))
                    agrees
                    [decreasing := less])
                formula.uses
                work
                agrees
            let before := formula.uses.foldLeft work (work use => work.visit sheet without [cell, ..path] use)
            let absent: before.outcomes.get cell = None := (inner.only cell (Map.getRemove rest cell)).trans fresh
            let given := inSheet cell formula found
            {
              agrees = none =>
                settleAgrees sheet before cell formula given absent (inner.agrees none) (inner.fixes none),
              clean = none => inner.clean none,
              grows = other outcome has =>
                let apart: other ≠ cell := same => match (rewrite same at has then fresh.flipped.trans has) with | ()
                (Map.getInsertOther before.outcomes _ _ _ apart).trans (inner.grows other outcome has),
              only = other missing =>
                let apart: other ≠ cell := same =>
                  match (rewrite same at missing then missing.flipped.trans found) with | ()
                (Map.getInsertOther before.outcomes _ _ _ apart).trans
                  (inner.only other ((Map.getRemoveOther rest _ _ apart).trans missing)),
              fixes = _ => fixedOne sheet _ cell (Inl (Map.containsInsertSame _ cell _))
            }
          | None =>
            match given: sheet.formulas.contains cell with
              | True =>
                { agrees = cases, clean = cases, grows = _ _ same => same, only = _ _ => byComputing, fixes = cases }
              | False => {
                agrees,
                clean = same => same,
                grows = _ _ same => same,
                only = _ _ => byComputing,
                fixes = _ =>
                  fixedOne sheet work cell
                    (Inr (Map.getNoneOfNotMem sheet.formulas cell (held => match given.flipped.trans held with | ())))
              }

--| A sheet without circles is worked out as its formulas say: every cell
--| holds what its formula gives when it reads the worked-out values.
theorem outcomesAgree ∀ (sheet: Sheet)
    (noCircle: (Work.of sheet).circles = [])
    (cell: Cell) (formula: Formula)
    (given: sheet.formulas.get cell = Some formula):
    (Work.of sheet).read cell = formula.value (Work.of sheet).read :=
  let nothing: AllAgree sheet Work.nothing := cell outcome found => match found with | ()
  let whole :=
    eachProgress sheet sheet.formulas
      (work cell => work.visit sheet sheet.formulas [] cell)
      (work cell agrees => visitProgress sheet work sheet.formulas [] cell (_ _ same => same) agrees)
      sheet.formulas.keys
      Work.nothing
      (_ => nothing)
  let asked: cell ∈ sheet.formulas.keys :=
    (Map.memKeys sheet.formulas cell).backward (Map.containsOfGet sheet.formulas cell formula given)
  match whole.fixes noCircle cell asked with
    | Inl worked =>
      let (outcome, found) := Map.getOfContains (Work.of sheet).outcomes cell worked
      let (own, has, agreed) := whole.agrees noCircle cell outcome found
      let same: own = formula := Option.someInjective (has.flipped.trans given)
      let reads: (Work.of sheet).read cell = outcome := Eq.cong (.getOrElse (Ok Blank)) found
      reads.trans (rewrite same.flipped then agreed.given)
    | Inr blank =>
      match blank.flipped.trans given with
        | ()

theorem outcomesAgreeExample: (Work.of
      (Sheet.put { formulas = Map.empty, formats = Map.empty } { row = 0, column = 0 } (Words "a"))).circles
      = [] :=
  byComputing
