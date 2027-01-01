-- What is proved about the circles that are reported.
namespace Sheet.Circles
import Sheet (..)
import Sheet.Proofs (stillThere)
import Sheet.Work (Work, removeSmaller)
import Std (List, Map, Option)

--| The formula of `user` mentions `used`.
def Uses (sheet: Sheet) (user used: Cell): Prop :=
  ∃ (formula: Formula) => sheet.formulas.get user = Some formula ∧ used ∈ formula.uses

--| `from` uses the first of `cells`, each of them the next, and the last of
--| them `to`.
def Leads (sheet: Sheet) (from: Cell) (cells: List Cell) (to: Cell): Prop := match cells with
  | [] => Uses sheet from to
  | [next, ..more] => Uses sheet from next ∧ Leads sheet next more to

--| Each cell uses the next, and the last uses the first.
def IsCircle (sheet: Sheet) (circle: List Cell): Prop := match circle with
  | [] => False
  | [first, ..more] => Leads sheet first more first

def AllCircles (sheet: Sheet) (work: Work): Prop := ∀ (circle ∈ work.circles) => IsCircle sheet circle

--| Each cell of `path` uses the one before it, and the first `cell`.
def Waiting (sheet: Sheet) (cell: Cell) (path: List Cell): Prop := match path with
  | [] => True
  | [user, ..more] => Uses sheet user cell ∧ Waiting sheet user more

--| `after` is the part of the circle that is already walked back over.
theorem backTo ∀ (sheet: Sheet) (cell current: Cell) (path after: List Cell)
    (waiting: Waiting sheet current path)
    (onPath: cell ∈ path)
    (leads: ∀ (user: Cell) => Uses sheet user current → Leads sheet user after cell):
    Leads sheet cell ((path.takeWhile (!= cell)).reverse ++ after) cell :=
  match path with
    | [user, ..more] =>
      if same: user = cell then
        let stops: (user != cell) = False := (apart => apart.read.read same)
        let back := leads user waiting.left
        rewrite stops then rewrite same at back then back
      let goesOn: (user != cell) = True := same
      let later: cell ∈ more := match onPath with
        | Inl here => (same here).impossible
        | Inr there => there
      let back := backTo sheet cell user more [user, ..after] waiting.right later (earlier uses =>
        (uses, leads user waiting.left))
      rewrite goesOn, List.reverseCons, List.appendAssoc then back

theorem eachKeeps ∀ (sheet: Sheet) (step: Work → Cell → Work) (cells: List Cell)
    (each: ∀ (work: Work) (cell ∈ cells) => AllCircles sheet work → AllCircles sheet (step work cell)) (work: Work)
    (sound: AllCircles sheet work):
    AllCircles sheet (cells.foldLeft work step) :=
  match cells with
    | [] => sound
    | [cell, ..more] =>
      eachKeeps sheet step more
        (work other member => each work other (Inr member))
        (step work cell)
        (each work cell (Inl byComputing) sound)

theorem visitCircles ∀ (sheet: Sheet) (work: Work) (rest: Map Cell Formula) (path: List Cell) (cell: Cell)
    (inSheet: ∀ (other: Cell) (formula: Formula) => rest.get other = Some formula
      → sheet.formulas.get other = Some formula)
    (gone: ∀ (other: Cell) => rest.get other = None → other ∈ sheet.formulas → other ∈ path)
    (waiting: Waiting sheet cell path)
    (sound: AllCircles sheet work):
    AllCircles sheet (work.visit sheet rest path cell)
    decreasing rest.size
:=
  rewrite Work.visit.unfold then
    match worked: work.outcomes.contains cell with
      | True => sound
      | False =>
        match found: rest.get cell with
          | Some formula =>
            let less := removeSmaller rest cell formula found
            let given := inSheet cell formula found
            eachKeeps sheet
              (work use => work.visit sheet (rest.remove cell) [cell, ..path] use)
              formula.uses
              (work use member sound =>
                visitCircles sheet work
                  (rest.remove cell)
                  [cell, ..path]
                  use
                  (other formula has => inSheet other formula (stillThere rest cell other formula has))
                  (other missing held =>
                    if same: other = cell then Inl same.flipped
                    Inr (gone other ((Map.getRemoveOther rest _ _ same).flipped.trans missing) held))
                  ((formula, given, member), waiting)
                  sound
                  [decreasing := less])
              work
              sound
          | None =>
            match given: sheet.formulas.contains cell with
              | True => circle member =>
                match member with
                  | Inl same =>
                    rewrite same.flipped then
                      let onPath := gone cell found given
                      let back := backTo sheet cell cell path [] waiting onPath (user uses => uses)
                      rewrite List.appendNil at back then back
                  | Inr older => sound circle older
              | False => sound

--| Every circle that is reported is one.
theorem circlesAreCircles ∀ (sheet: Sheet) (circle: List Cell)
    (reported: circle ∈ (Work.of sheet).circles):
    IsCircle sheet circle :=
  eachKeeps sheet
    (work cell => work.visit sheet sheet.formulas [] cell)
    sheet.formulas.keys
    (work cell member sound =>
      visitCircles sheet work sheet.formulas [] cell
        (_ _ same => same)
        (other missing held => match (Map.contains.eq.none sheet.formulas other missing).flipped.trans held with | ())
        byComputing
        sound)
    Work.nothing
    (_ none => none.impossible)
    circle
    reported
