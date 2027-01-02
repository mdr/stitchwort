-- The command line: diff, apply and merge.
namespace Patch.Cli
import Patch (..)
import Std (ExitStatus, Files, IO, List, Text)

def usage: Text := """
  usage: patch diff [--ignore-blanks] OLD NEW
         patch apply [--reverse] FILE PATCH
         patch merge BASE MINE THEIRS
  exit status: 0 the same, or done; 1 different, or conflicts; 2 an error"""

def trouble: ExitStatus := ExitStatus.of 2

def refuse (why: Text): {IO} ExitStatus :=
  IO.printError "patch: ${why}"
  trouble

def read (name: Text): {Files} Result Text Text := match Files.read name.toPath with
  | Ok text => Ok text
  | Err error => Err "${error}"

def runDiff (compare: Text → Text → List (Hunk Text)) (oldName newName: Text): {IO, Files} ExitStatus :=
  match read oldName, read newName with
    | Ok old, Ok new =>
      let hunks := compare old new
      if hunks.isEmpty then ExitStatus.success
      else
        IO.write (printPatch hunks)
        ExitStatus.failure
    | Err why, _ => refuse why
    | _, Err why => refuse why

def runApply (reversed: Bool) (name patchName: Text): {IO, Files} ExitStatus := match read name, read patchName with
  | Ok text, Ok patch =>
    match (if reversed then unapplyText patch text else applyText patch text) with
      | Ok made =>
        IO.write made
        ExitStatus.success
      | Err why => refuse why
  | Err why, _ => refuse why
  | _, Err why => refuse why

def runMerge (baseName mineName theirsName: Text): {IO, Files} ExitStatus :=
  match read baseName, read mineName, read theirsName with
    | Ok base, Ok mine, Ok theirs =>
      let pieces := merge (piecesOf base) (piecesOf mine) (piecesOf theirs)
      IO.write (textOf (printMerge pieces))
      if pieces.any .isConflict then ExitStatus.failure else ExitStatus.success
    | Err why, _, _ => refuse why
    | _, Err why, _ => refuse why
    | _, _, Err why => refuse why

def program (arguments: List Text): {IO, Files} ExitStatus := match arguments with
  | ["diff", "--ignore-blanks", old, new] => runDiff looseDiffTexts old new
  | ["diff", old, new] => runDiff diffTexts old new
  | ["apply", "--reverse", file, patch] => runApply True file patch
  | ["apply", file, patch] => runApply False file patch
  | ["merge", base, mine, theirs] => runMerge base mine theirs
  | _ => refuse usage

def main(): {IO} ExitStatus := Files.onDisk (() => program IO.args())
