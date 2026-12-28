-- An unknown set aside for a placeholder must still fail where it can't be
-- solved for another reason. `link rest => byComputing` proves an equation
-- between `_blank (_walk [link, ..rest])` and a call that holds `key link`,
-- while `key`'s own `.blank` and `.walk` wait for `link`'s type. It is put off
-- until the expected type says what `blank` and `walk` are, and it's its
-- failure before that which puts it off (SW-6497, from the formatter's
-- `patternLinksBlank`).
import Std (List)

type Word = { text: Text, gap: Text }
type Shape = { word: Word, size: Nat }

def Word.blank (word: Word): Word := { word | gap = "" }
def Shape.walk (shape: Shape) (keep: Word → Word): Shape := { shape | word = keep shape.word }

def WordsAlike (word twin: Word): Prop := word.blank = twin.blank
def ShapesAlike (shape twin: Shape): Prop := shape.walk Word.blank = twin.walk Word.blank
def LinksAlike (link twin: (Word, Shape)): Prop := WordsAlike link.fst twin.fst ∧ ShapesAlike link.snd twin.snd

def walkLinks (keep: Word → Word): List (Word, Shape) → List (Word, Shape)
  | [] => []
  | [(word, shape), ..rest] => [(keep word, shape.walk keep), ..walkLinks keep rest]

def blankLinks: List (Word, Shape) → List (Word, Shape)
  | [] => []
  | [(word, shape), ..rest] => [(word, shape), ..blankLinks rest]

def prepend (key: (Word, Shape)) (rest: List (Word, Shape)): List (Word, Shape) := [key, ..rest]

theorem alikeLists ∀ [walk blank: List a → List a] [key: a → k] [rel: a → a → Prop] (join: k → List a → List a)
    (cons: ∀ (x: a) (rest: List a) => blank (walk [x, ..rest]) = join (key x) (blank (walk rest)))
    (same: ∀ (x y: a) => rel x y → key x = key y) (xs ys: List a)
    (alike: List.All2 rel xs ys):
    blank (walk xs) = blank (walk ys) :=
  List.all2Join [f := blank ∘ walk] [key := key] join cons same xs ys alike

theorem linksBlank ∀ (links twins: List (Word, Shape))
    (alike: List.All2 LinksAlike links twins):
    blankLinks (walkLinks Word.blank links) = blankLinks (walkLinks Word.blank twins) :=
  alikeLists
    [key := link => (link.fst.blank, link.snd.walk Word.blank)]
    prepend
    (link rest => byComputing)
    (x y same => rewrite same.left, same.right)
    links
    twins
    alike
