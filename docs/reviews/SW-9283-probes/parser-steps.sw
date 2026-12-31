-- A right proof about a parser of n pairs of steps: 0.01 s, 0.24 s, 1.6 s for one, two, three pairs.
import Std (Char, List, Parse, Text)
def one (): {Parse Char} Text := Parse.takeWhile (!= ' ')
def line (): {Parse Char} List Text :=
  let a := one()
  Parse.spaces()
  let b := one()
  Parse.spaces()
  let c := one()
  Parse.spaces()
  [a, b, c]
theorem runs ∀ (word: List Char) (text: Text)
    (p: ∀ (rest: List Char) => Parse.RunsOn one (word ++ rest) rest text)
    (s: ∀ (rest: List Char) => Parse.RunsOn Parse.spaces ([' '] ++ rest) rest ()):
    Parse.RunsOn line (word ++ ([' '] ++ (word ++ ([' '] ++ (word ++ ([' '] ++ [])))))) [] [text, text, text] :=
  Parse.runsOnThen
    (p _)
    (Parse.runsOnThen
      (s _)
      (Parse.runsOnThen
        (p _)
        (Parse.runsOnThen
          (s _)
          (Parse.runsOnThen (p _) (Parse.runsOnThen (s _) (Parse.runsOnDone byComputing byComputing))))))
