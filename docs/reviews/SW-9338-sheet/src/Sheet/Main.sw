-- The commands.
namespace Sheet.Main
import Sheet (..)
import Sheet.Work (Work, removeSmaller)
import Sheet.Read (cell, newFormula, readSheet)
import Std (Args, ExitStatus, Fail, Files, IO, List, Map, Nat, Parse, Path, Set, Text)

type Options = { file: Path, command: List Text }

def program: Args.Program := {
  name = "sheet",
  about = "Works out a sheet. Commands: show, csv, set CELL FORMULA (which cells change), why CELL (what it is made from)."
}

def options: Args.Spec Options :=
  Args.Spec.start ((file: Path) (command: List Text) => ({ file, command }: Options))
    |> .and (Args.option "file" (default := "sheet.txt".toPath) (help := "The sheet, a cell a line."))
    |> .and (Args.arguments "COMMAND" (atLeast := 1) (help := "show, csv, set or why, and what it needs."))

def main(): {IO, Fail} ExitStatus := Args.run program options (options =>
  Files.onDisk (() =>
    let text := (Files.read options.file).mapError (error => "${error}") |> .orFail
    run text options.command |> .forEach IO.print))

--| What a command prints for the sheet in `text`.
def run (text: Text) (command: List Text): {Fail} List Text :=
  let sheet := (readSheet text).mapError (.joinWith "\n") |> .orFail
  match command with
    | ["show"] => table sheet (Work.of sheet)
    | ["csv"] => csv sheet (Work.of sheet)
    | ["set", name, formula] =>
      changes sheet (cellNamed name) (Fail.context "the formula" (() => Parse.line formula newFormula))
    | ["why", name] => why sheet (cellNamed name)
    | _ => Fail.fail "say show, csv, set CELL FORMULA or why CELL"

def cellNamed (name: Text): {Fail} Cell := Fail.context "the cell" (() => Parse.line name cell)

--| Every row of the block from A1 to the last cell that is filled in.
def rows (sheet: Sheet) (shown: Cell → Text): List (List Text) :=
  let cells := sheet.formulas.keys
  let width := cells.map (.column + 1) |> .maximum |> .getOrElse 0
  let height := cells.map (.row + 1) |> .maximum |> .getOrElse 0
  (0 ..< height).map (row => (0 ..< width).map (column => shown { row, column }))

def table (sheet: Sheet) (work: Work): List Text :=
  let body := (rows sheet (cell => sheet.shown cell (work.read cell))).withIndex.map (((index, texts)) =>
    ["${index + 1}", ..texts])
  let heads := ["", ..((body.head.getOrElse []).drop 1).withIndex.map (((column, _)) => columnName column)]
  let lines := [heads, ..body]
  let widths := lines.transpose.map (texts => (texts.map .length).maximum.getOrElse 0)
  let laidOut := lines.map (texts => (texts.zipWith widths (text width => text.padLeft width ' ')).joinWith "  ")
  [..laidOut, ..circleLines sheet work]

def csvField (text: Text): Text := if text.any (c => c ∈ [',', '"', '\n']) then quoted text else text

def csv (sheet: Sheet) (work: Work): List Text :=
  (rows sheet (cell => (work.read cell).text)).map (texts => (texts.map csvField).joinWith ",")

--| The circles, then the cells that are on none of them but use one.
def circleLines (sheet: Sheet) (work: Work): List Text :=
  let onCircles := work.circles.concat.toSet
  let circles := work.circles.reverse.map (circle => "circle: ${circleText circle}")
  let behind := sheet.formulas.keys.filter (cell => work.read cell == Err Circular && cell ∉ onCircles)
  [..circles, ..behind.map (cell => "${cell} depends on a circle")]

def circleText (circle: List Cell): Text := [..circle, ..circle.take 1].map (cell => "${cell}") |> .joinWith " -> "

def changes (sheet: Sheet) (cell: Cell) (formula: Formula): List Text :=
  let before := Work.of sheet
  let changed := sheet.put cell formula
  let after := Work.of changed
  let lines := changed.formulas.keys.filterMap (cell =>
    let (old, new) := (before.read cell, after.read cell)
    if old == new then None else Some "${cell}: ${old.text} -> ${new.text}")
  [..if lines.isEmpty then ["nothing changes"] else lines, ..circleLines changed after]

--| The lines told so far, the newest first, and the cells they explain.
type Telling = { lines: List Text, told: Set Cell }

--| A line for `cell`, its formula and its value, and under it those of the
--| cells it uses, each explained once. `rest` is the formulas of the cells
--| that this one isn't told under.
def Telling.add (telling: Telling) (sheet: Sheet) (work: Work) (rest: Map Cell Formula) (depth: Nat) (cell: Cell):
    Telling
    decreasing rest.size
:=
  match found: rest.get cell with
    | None => telling
    | Some formula =>
      let line := "${"  ".repeat depth}${cell} = ${formula} is ${sheet.shown cell (work.read cell)}"
      if cell ∈ telling.told then { telling | lines = ["${line} (see above)", ..telling.lines] }
      else
        let begun: Telling := { lines = [line, ..telling.lines], told = telling.told.insert cell }
        formula.uses.unique.foldLeft begun (telling use =>
          telling.add sheet work
            (rest.remove cell)
            (depth + 1)
            use
            [decreasing := removeSmaller rest cell formula found])

def why (sheet: Sheet) (cell: Cell): {Fail} List Text :=
  if !sheet.formulas.contains cell then Fail.fail "${cell} is blank"
  let nothing: Telling := { lines = [], told = Set.empty }
  (nothing.add sheet (Work.of sheet) sheet.formulas 0 cell).lines.reverse
