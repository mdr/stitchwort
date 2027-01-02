-- The patch file: hunks as text, and text as hunks.
--
-- A text is its pieces between newlines, so "a\n" is ["a", ""]: a last line
-- without a newline is a text whose last piece isn't "". A hunk is a header
-- line, `@@ -3,7 +3,8 @@` (where it starts and how many pieces it covers, in the
-- old text and the new), then a line for each piece with a mark before it: a
-- space (kept), `-` (deleted) or `+` (inserted).
namespace Patch
import Std (List, Nat, Parse, Result, Text)

def piecesOf (text: Text): List Text := text.splitList '\n'
def textOf (pieces: List Text): Text := Text.join pieces '\n'

type Header = { oldStart: Nat, oldCount: Nat, newStart: Nat, newCount: Nat }

def Hunk.header (hunk: Hunk a): Header :=
  { oldStart = hunk.oldStart, oldCount = hunk.oldCount, newStart = hunk.newStart, newCount = hunk.newCount }

def Header.print (header: Header): Text :=
  "@@ -${header.oldStart},${header.oldCount} +${header.newStart},${header.newCount} @@"

def printEdit: Edit Text → Text
  | Keep line => " " ++ line
  | Delete line => "-" ++ line
  | Insert line => "+" ++ line

def Hunk.print (hunk: Hunk Text): List Text := [hunk.header.print, ..hunk.edits.map printEdit]

def printRows (hunks: List (Hunk Text)): List Text := hunks.flatMap .print

def printPatch (hunks: List (Hunk Text)): Text := textOf (printRows hunks ++ [""])

def headerNumbers(): {Parse Char} Header :=
  Parse.text "@@ -"
  let oldStart := Parse.nat()
  Parse.char ','
  let oldCount := Parse.nat()
  Parse.text " +"
  let newStart := Parse.nat()
  Parse.char ','
  let newCount := Parse.nat()
  Parse.text " @@"
  { oldStart, oldCount, newStart, newCount }

type PatchRow = | HeaderRow (header: Header) | EditRow (edit: Edit Text)

def readRow (row: Text): Result PatchRow Text := match row with
  | " " ++ line => Ok (EditRow (Keep line))
  | "-" ++ line => Ok (EditRow (Delete line))
  | "+" ++ line => Ok (EditRow (Insert line))
  | "@" ++ _ =>
    match Parse.run row.toList headerNumbers with
      | Ok header => Ok (HeaderRow header)
      | Err _ => Err "expected a hunk's header such as '@@ -3,7 +3,8 @@', got '${row}'"
  | _ => Err "expected '@@', or a line that starts with ' ', '-' or '+', got '${row}'"

--| What the rows from some line on hold: the edits of a hunk whose header is
--| above them, then whole hunks.
type Reading = { loose: List (Edit Text), hunks: List (Hunk Text) }

def checkHunk (line: Nat) (header: Header) (edits: List (Edit Text)): Result (Hunk Text) Text :=
  let hunk: Hunk Text := { oldStart = header.oldStart, newStart = header.newStart, edits }
  if hunk.oldCount ≠ header.oldCount then
    Err "line ${line}: the header says ${header.oldCount} old lines, but ${hunk.oldCount} follow"
  else if hunk.newCount ≠ header.newCount then
    Err "line ${line}: the header says ${header.newCount} new lines, but ${hunk.newCount} follow"
  else Ok hunk

def readRows (line: Nat) (rows: List Text): Result Reading Text := match rows with
  | [] | [""] => Ok { loose = [], hunks = [] }
  | [row, ..rest] =>
    match readRow row with
      | Err why => Err "line ${line}: ${why}"
      | Ok (EditRow edit) => (readRows (line + 1) rest).map (after => { after | loose = [edit, ..after.loose] })
      | Ok (HeaderRow header) => (readRows (line + 1) rest).flatMap (after =>
        (checkHunk line header after.loose).map (hunk => { loose = [], hunks = [hunk, ..after.hunks] }))

def readPatch (text: Text): Result (List (Hunk Text)) Text := match readRows 1 (piecesOf text) with
  | Err why => Err why
  | Ok { loose = [], hunks } => Ok hunks
  | Ok _ => Err "line 1: expected a hunk's header such as '@@ -3,7 +3,8 @@' first"
