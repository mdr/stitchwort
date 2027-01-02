-- A printed patch is read back as it was.
namespace Patch.Spec
import Patch (..)
import Std (Bool, byDecision, List, Nat, Parse, Result, Text)

--| A header's text, grouped from the right as the parser takes it.
def headerChars (header: Header): List Char :=
  "@@ -".toList
    ++ (header.oldStart.toText.toList
      ++ [
        ',',
        ..header.oldCount.toText.toList
          ++ (" +".toList ++ (header.newStart.toText.toList ++ [',', ..header.newCount.toText.toList ++ " @@".toList]))
      ])

theorem headerCharsPrinted ∀ (header: Header): header.print.toList = headerChars header := byComputing

theorem headerRuns ∀ (header: Header): Parse.RunsOn headerNumbers (headerChars header) [] header :=
  Parse.runsOnThen
    (Parse.runsText "@@ -" _)
    (Parse.runsOnThen
      (Parse.runsNatText header.oldStart _ byComputing)
      (Parse.runsOnThen
        (Parse.runsChar ',' _)
        (Parse.runsOnThen
          (Parse.runsNatText header.oldCount _ byComputing)
          (Parse.runsOnThen
            (Parse.runsText " +" _)
            (Parse.runsOnThen
              (Parse.runsNatText header.newStart _ byComputing)
              (Parse.runsOnThen
                (Parse.runsChar ',' _)
                (Parse.runsOnThen
                  (Parse.runsNatText header.newCount _ byComputing)
                  (Parse.runsOnMap (_ => header) (Parse.runsText " @@" [])))))))))

theorem readHeader ∀ (header: Header): readRow header.print = Ok (HeaderRow header) :=
  let runs: Parse.Runs headerNumbers (headerChars header) [] header :=
    rewrite List.appendNil (headerChars header) then headerRuns header
  let read: Parse.run header.print.toList headerNumbers = Ok header := Parse.runsRun _ _ _ runs
  rewrite read

theorem readEdit ∀ (edit: Edit Text): readRow (printEdit edit) = Ok (EditRow edit) := match edit with
  | Keep line => byComputing
  | Delete line => byComputing
  | Insert line => byComputing

--| Edit rows in front of rows that read go in front of the loose edits.
theorem readEdits ∀ (edits: List (Edit Text)) (rows: List Text) (reading: Reading)
    (reads: ∀ (line: Nat) => readRows line rows = Ok reading) (line: Nat):
    readRows line (edits.map printEdit ++ rows) = Ok { reading | loose = edits ++ reading.loose } :=
  match edits with
    | [] => reads line
    | [edit, ..more] =>
      let ih := readEdits more rows reading reads (line + 1)
      match edit with
        | Keep text => rewrite ih
        | Delete text => rewrite ih
        | Insert text => rewrite ih

theorem checkOwnHunk ∀ (line: Nat) (hunk: Hunk Text): checkHunk line hunk.header hunk.edits = Ok hunk := cases

theorem readPrinted ∀ (hunks: List (Hunk Text)) (line: Nat):
    readRows line (printRows hunks ++ [""]) = Ok { loose = [], hunks } :=
  match hunks with
    | [] => byComputing
    | [hunk, ..more] =>
      let rest: ∀ (line: Nat) => readRows line (printRows more ++ [""]) = Ok { loose = [], hunks = more } :=
        readPrinted more
      let body := readEdits hunk.edits _ _ rest (line + 1)
      let split: printRows [hunk, ..more] ++ [""]
        = [hunk.header.print, ..hunk.edits.map printEdit ++ (printRows more ++ [""])] :=
        rewrite List.appendAssoc (hunk.edits.map printEdit) (printRows more) [""]
      rewrite split, readHeader hunk.header, body, List.appendNil hunk.edits, checkOwnHunk line hunk

theorem numberOneLine ∀ (number: Nat): '\n' ∉ number.toText.toList := member =>
  Bool.falseNotTrue ((Nat.toTextAllDigits number).read _ member)

theorem notInJoined ∀ [x: a] [front back: List a] (one: x ∉ front) (two: x ∉ back): x ∉ front ++ back := member =>
  match List.memAppend.forward member with
    | Inl inFront => one inFront
    | Inr inBack => two inBack

theorem headerOneLine ∀ (header: Header): '\n' ∉ header.print.toList :=
  notInJoined
    [front := "@@ -".toList]
    byDecision
    (notInJoined
      (numberOneLine header.oldStart)
      (notInJoined
        [front := [',']]
        byDecision
        (notInJoined
          (numberOneLine header.oldCount)
          (notInJoined
            [front := " +".toList]
            byDecision
            (notInJoined
              (numberOneLine header.newStart)
              (notInJoined
                [front := [',']]
                byDecision
                (notInJoined (numberOneLine header.newCount) (byDecision: '\n' ∉ " @@".toList))))))))

theorem rowsOneLine ∀ (hunks: List (Hunk Text))
    (plain: OneLineEach hunks):
    ∀ (row ∈ printRows hunks ++ [""]) => '\n' ∉ row.toList :=
  row member =>
    match List.memAppend.forward member with
      | Inr (Inl last) => rewrite <- last then byDecision
      | Inr (Inr ())
      | Inl inRows =>
        let (hunk, inHunks, inPrint) := List.memFlatMap.forward inRows
        match inPrint with
          | Inl isHeader => rewrite <- isHeader then headerOneLine hunk.header
          | Inr inEdits =>
            let (edit, inHunk, same) := List.memMap.forward inEdits
            rewrite <- same then plain hunk inHunks edit inHunk

theorem rowsNotNone ∀ (hunks: List (Hunk Text)): printRows hunks ++ [""] ≠ [] := cases
