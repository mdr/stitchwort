-- What is wrong with a folder of notes.
namespace Pages.Check
import Pages.Note (..)
import Std (List, Map, Set, Text)

type Complaint =
  | NoSuchNote (name: Text)
  | SameName (other: Text)
  | IndexTaken
  | SkippedLevel (after: Nat) (found: Nat)
  | NeverClosed

type Problem = { file: Text, line: Nat, what: Complaint }

def Complaint.text: Complaint → Text
  | NoSuchNote name => "there is no note called '${name}'"
  | SameName other => "this note has the same name as ${other}"
  | IndexTaken => "a note can't be called 'index': that page lists all notes"
  | SkippedLevel 0 found => "the first heading has level ${found}, not 1"
  | SkippedLevel after found => "a heading of level ${found} after one of level ${after}"
  | NeverClosed => "this block of code is never closed"

def Problem.text (problem: Problem): Text := "${problem.file}:${problem.line}: ${problem.what.text}"

def deadLinks (names: Set Text) (note: Note): List Problem :=
  note.links.filter (link => link.snd ∉ names)
    |> .map (link => { file = note.file, line = link.fst, what = NoSuchNote link.snd })

def skips (file: Text) (before: Nat): List Block → List Problem
  | [] => []
  | [Heading level line, ..rest] =>
    let later := skips file level.depth rest
    if level.depth > before + 1 then [{ file, line = line.number, what = SkippedLevel before level.depth }, ..later]
    else later
  | [_, ..rest] => skips file before rest

def unclosed (note: Note): List Problem :=
  note.blocks.filterMap (match some
    | CodeBlock opened _ False => { file = note.file, line = opened, what = NeverClosed })

def clashes (seen: Map Text Text): List Note → List Problem
  | [] => []
  | [note, ..rest] =>
    match seen.get note.name with
      | Some other => [{ file = note.file, line = 1, what = SameName other }, ..clashes seen rest]
      | None =>
        let later := clashes (seen.insert note.name note.file) rest
        if note.name == "index" then [{ file = note.file, line = 1, what = IndexTaken }, ..later] else later

def check (notes: List Note): List Problem :=
  let names := notes.map .name |> .toSet
  let own := notes.flatMap (note => deadLinks names note ++ skips note.file 0 note.blocks ++ unclosed note)
  (clashes Map.empty notes ++ own).sortOn (problem => (problem.file, problem.line))
