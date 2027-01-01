-- Working a sheet out: each cell after the cells it uses.
namespace Sheet.Work
import Sheet (..)
import Std (List, Map)

--| The cells worked out so far, and the circles met on the way, each from
--| one of its cells, every cell using the next and the last the first.
type Work = { outcomes: Map Cell Outcome, circles: List (List Cell) }

def Work.nothing: Work := { outcomes = Map.empty, circles = [] }

def Work.read (work: Work) (cell: Cell): Outcome := (work.outcomes.get cell).getOrElse (Ok Blank)

--| Whether working out `cell` can't come before its own use: it is being
--| worked out right now, or it uses a circle itself.
def Work.stuckOn (work: Work) (sheet: Sheet) (cell: Cell): Bool := match work.outcomes.get cell with
  | Some outcome => outcome == Err Circular
  | None => sheet.formulas.contains cell

def Work.settle (work: Work) (sheet: Sheet) (cell: Cell) (formula: Formula): Work :=
  let outcome := if formula.uses.any (work.stuckOn sheet) then Err Circular else formula.value work.read
  { work | outcomes = work.outcomes.insert cell outcome }

--| Without an entry it holds, a map is smaller.
theorem removeSmaller ∀ [value: Type] (map: Map Cell value) (cell: Cell) (held: value)
    (found: map.get cell = Some held):
    (map.remove cell).size < map.size :=
  let without := map.remove cell
  let gone: without.contains cell = False := Map.contains.eq.none without cell (Map.getRemove map cell)
  let whole: without.insert cell held = map := Map.ext (without.insert cell held) map (other =>
    if same: other = cell then rewrite same, Map.getInsert then found.flipped
    rewrite Map.getInsertOther, Map.getRemoveOther)
  let size := Map.sizeInsert without cell held
  rewrite whole, gone at size then arithmetic

--| Works out `cell`, and before it every cell it uses. `path` is the cells
--| that are waiting for this one, the nearest first, and `rest` the formulas
--| of all the others.
def Work.visit (work: Work) (sheet: Sheet) (rest: Map Cell Formula) (path: List Cell) (cell: Cell): Work
    decreasing rest.size
:=
  if work.outcomes.contains cell then work
  else
    match found: rest.get cell with
      | Some formula =>
        formula.uses.foldLeft work (work use =>
          work.visit sheet (rest.remove cell) [cell, ..path] use [decreasing := removeSmaller rest cell formula found])
          |> .settle sheet cell formula
      | None =>
        if sheet.formulas.contains cell then
          { work | circles = [[cell, ..(path.takeWhile (!= cell)).reverse], ..work.circles] }
        else work

--| The whole sheet, worked out.
def Work.of (sheet: Sheet): Work :=
  sheet.formulas.keys.foldLeft Work.nothing (work cell => work.visit sheet sheet.formulas [] cell)
