-- The addition: a diff that ignores blanks at line ends.
namespace Patch
import Std (DecEq, List, Text)

--| The same script over the items themselves, for one found between their
--| keys: a kept or deleted item is the old list's, an inserted one the new's.
def restore (edits: List (Edit k)) (old new: List a): List (Edit a) := match edits, old, new with
  | [Keep _, ..rest], [x, ..xs], [_, ..ys] => [Keep x, ..restore rest xs ys]
  | [Delete _, ..rest], [x, ..xs], ys => [Delete x, ..restore rest xs ys]
  | [Insert _, ..rest], xs, [y, ..ys] => [Insert y, ..restore rest xs ys]
  | _, _, _ => []

--| The edits between two lists whose items count as equal if their keys are.
def diffBy [auto eq: DecEq k] (key: a → k) (old new: List a): List (Edit a) :=
  restore (diff (old.map key) (new.map key)) old new

def looseDiffTexts (old new: Text): List (Hunk Text) := hunksOf 3 (diffBy .trimEnd (piecesOf old) (piecesOf new))
