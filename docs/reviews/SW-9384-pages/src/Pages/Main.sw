namespace Pages.Main
import Pages.Check (..)
import Pages.Note (..)
import Pages.Read (blocks)
import Pages.Render (..)
import Std (ExitStatus, FileError, FileKind, Files, IO, List, Path, Result, Text)

def usage: Text := "usage: pages build IN OUT\n       pages check IN"

def isNote (file: Text): Bool := file.endsWith ".md" || file.endsWith ".txt"

-- "tea.time.md" is the note "tea.time".
def noteName (file: Text): Text := file.stripSuffix ".md" |> .orElse (file.stripSuffix ".txt") |> .getOrElse file

def readNote (folder: Path) (file: Text): {Files} Result Note FileError :=
  Files.read (folder.child file) |> .map (text => { name = noteName file, file, blocks = blocks text })

def readNotes (folder: Path): {Files} Result (List Note) FileError := match Files.list folder with
  | Err error => Err error
  | Ok entries =>
    let files := [for entry in entries, if entry.kind == File && isNote entry.name => entry.name]
    Result.traverse files (file => readNote folder file)

def writePages (folder: Path) (pages: List Page): {Files} Result (List ()) FileError :=
  Result.traverse pages (page => Files.write (folder.child page.file, page.text))

def checked (folder: Path) (next: List Note → {Files, IO} ExitStatus): {Files, IO} ExitStatus :=
  match readNotes folder with
    | Err error =>
      IO.printError "${error}"
      ExitStatus.failure
    | Ok notes =>
      match check notes with
        | [] => next notes
        | problems =>
          problems.forEach (problem => IO.print problem.text)
          ExitStatus.failure

def main(): {IO} ExitStatus := Files.onDisk (() =>
  match IO.args() with
    | ["check", folder] => checked folder.toPath (_ => ExitStatus.success)
    | ["build", folder, out] => checked folder.toPath (notes =>
      match writePages out.toPath (build notes) with
        | Ok _ =>
          IO.print "${notes.length} notes written to ${out}"
          ExitStatus.success
        | Err error =>
          IO.printError "${error}"
          ExitStatus.failure)
    | _ =>
      IO.printError usage
      ExitStatus.of 2)
