-- Copy into SW-9413-patch/src/Patch with a `namespace` line to run it.
-- The same table of odd cases on every runner; prints one line a case.
import Patch (..)
import Std (IO, List, Nat, Text)

def texts: List Text := ["", "\n", "\n\n", "a", "a\n", "a\r\n", "\r", "a\r\nb\r", "\u{2028}\n\u{85}\n\u{0}\n",
  "\u{1F600}\n\u{1F601}\n", "\u{1F600}", "e\u{301}\n", "\u{E9}\n", "\u{FEFF}a\n",
  "\u{D7FF}\u{E000}\u{FFFF}\u{10000}\u{10FFFF}", "@@ -1,1 +1,1 @@\n-a\n+b\n", " \n", "-\n+\n", "b\na\nb\na\n",
  "a\nb\na\nb"]

def weigh (text: Text): Nat := text.toList.foldLeft 7 (sum c => (sum * 1114112 + c.toNat) % 1000000007)

def results: List (Nat, Nat, Nat, Nat) := texts.flatMap (old =>
  texts.map (new =>
    let patch := printPatch (diffTexts old new)
    let merged := printMerge (merge (piecesOf old) (piecesOf new) (piecesOf "a\nb\n\u{1F600}")) |> Text.join '\n'
    let wrong := match applyText patch new with
      | Ok text => weigh text
      | Err why => weigh why
    (weigh patch, patch.length, weigh merged, wrong)))

def main(): {IO} () := IO.write "${results}\n"
