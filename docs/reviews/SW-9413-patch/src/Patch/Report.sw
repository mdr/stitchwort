-- What the tool says: misfits, and a merge with its conflicts marked.
namespace Patch
import Std (List, Option, Text)

def quoted: Option Text → Text
  | Some line => Show.toSource line
  | None => "the end of the file"

def Misfit.describe: Misfit Text → Text
  | Overlaps hunk start atLeast => "hunk ${hunk} starts at line ${start}, but it can't start before line ${atLeast}"
  | PastEnd hunk start length => "hunk ${hunk} starts at line ${start}, but the file ends at line ${length}"
  | WrongNewStart hunk start should =>
    "hunk ${hunk} says the new text starts at line ${start}, but the hunks before it put it at line ${should}"
  | Differs hunk mismatch =>
    "hunk ${hunk} doesn't fit: line ${mismatch.at} should be ${Show.toSource mismatch.expected}, but it is ${quoted mismatch.found}"

def Piece.print: Piece Text → List Text
  | Settled lines => lines
  | Conflict { base, mine, theirs } =>
    ["<<<<<<< mine", ..mine, "||||||| base", ..base, "=======", ..theirs, ">>>>>>> theirs"]

def Piece.isConflict: Piece a → Bool := matches | Conflict _

def printMerge (pieces: List (Piece Text)): List Text := pieces.flatMap .print

def diffTexts (old new: Text): List (Hunk Text) := hunksOf 3 (diff (piecesOf old) (piecesOf new))

def applyText (patch old: Text): Result Text Text := match readPatch patch with
  | Err why => Err "the patch, ${why}"
  | Ok hunks =>
    match applyHunks hunks (piecesOf old) with
      | Ok lines => Ok (textOf lines)
      | Err misfit => Err misfit.describe

def unapplyText (patch new: Text): Result Text Text := match readPatch patch with
  | Err why => Err "the patch, ${why}"
  | Ok hunks =>
    match applyHunks (reverseHunks hunks) (piecesOf new) with
      | Ok lines => Ok (textOf lines)
      | Err misfit => Err misfit.describe
