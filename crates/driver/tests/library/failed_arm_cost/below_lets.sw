import Std (Bool, List, Nat, Option, Parse, Text)
import Std.Parse (Located)

-- Tokens, and the expressions read from them.

type Token = | Num (number: Nat) | Key (text: Text)

type Expr = | Lit (number: Nat) | Minus (inner: Expr)

def Expr.tokens: Expr → List Token
  | Lit number => [Num number]
  | Minus inner => [Key "-", ..inner.tokens]

def isKey (text: Text) (token: Located Token): Option () := if token.value == Key text then Some () else None

def key (text: Text): {Parse (Located Token)} () := Parse.one "'${text}'" (isKey text)

def number: Located Token → Option Expr := match some | { value = Num n, .. } => Lit n

def negative (whole: () → {Parse (Located Token)} Expr): {Parse (Located Token)} Expr :=
  key "-"
  Minus whole()

def brackets (whole: () → {Parse (Located Token)} Expr): {Parse (Located Token)} Expr :=
  key "("
  let inner := whole()
  key ")"
  inner

def atom (whole: () → {Parse (Located Token)} Expr): {Parse (Located Token)} Expr :=
  Parse.oneOf [() => Parse.one "a number" number, () => negative whole, () => brackets whole]

theorem mapSplit ∀ (f: a → b) (read: List a) (xs ys: List b)
    (h: read.map f = xs ++ ys):
    ∃ (front back: List a) => read = front ++ back ∧ front.map f = xs ∧ back.map f = ys :=
  match xs with
    | [] => ([], read, byComputing, byComputing, h)
    | [x, ..more] =>
      match read with
        | [item, ..rest] =>
          let first: f item = x := cases
          let others: rest.map f = more ++ ys := cases
          let (front, back, whole, frontIs, backIs) := mapSplit f rest more ys others
          ([item, ..front], back, (rewrite whole), (rewrite first, frontIs), backIs)

theorem mapOne ∀ (f: a → b) (read: List a) (x: b) (h: read.map f = [x]): ∃ (item: a) => read = [item] ∧ f item = x :=
  match read with | [item] => (item, byComputing, cases)

def NestedRuns (self: () → {Parse (Located Token)} Expr): Prop :=
  ∀ (read rest: List (Located Token)) (e: Expr) => read.map .value = e.tokens → Parse.Runs self read rest e

theorem keyRuns ∀ (text: Text) (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key text):
    Parse.Runs (() => key text) [item] rest () :=
  let same: (Key text == Key text) = True := (byComputing: Key text = Key text)
  Parse.runsOne _ (isKey text) item () rest (rewrite is, same)

theorem notKey ∀ (text other: Text) (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key other)
    (differ: (Key other == Key text) = False):
    Parse.Declines (() => key text) [item, ..rest] :=
  Parse.declinesOne _ (isKey text) item rest (rewrite is, differ)

theorem notNumber ∀ (text: Text) (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key text):
    Parse.Declines (() => Parse.one "a number" number) [item, ..rest] :=
  Parse.declinesOne _ number item rest (match item with | { value, offset, length } => rewrite (is: value = Key text))

-- The mistake is what `declinesBind` is told comes after the `-`: `self()`, and
-- not `Minus self()`.
theorem bracketsRun ∀ (self: () → {Parse (Located Token)} Expr) (e: Expr) (read rest: List (Located Token))
    (written: read.map .value = [Key "(", ..e.tokens ++ [Key ")"]])
    (nested: NestedRuns self):
    Parse.Runs (() => atom self) read rest e :=
  match read with
    | [open, ..others] =>
      let isOpen: open.value = Key "(" := cases
      let (inner, last, split, innerIs, lastIs) := mapSplit .value others e.tokens [Key ")"] cases
      let (close, only, isClose) := mapOne .value last (Key ")") lastIs
      let run: Parse.Runs (() => brackets self) [open, ..inner ++ [close]] rest e :=
        rewrite List.appendAssoc inner [close] rest then
          Parse.runsOnThen
            (keyRuns "(" open _ isOpen)
            (Parse.runsOnThen
              (nested inner [close, ..rest] e innerIs)
              (Parse.runsOnMap (_ => e) (keyRuns ")" close rest isClose)))
      rewrite split, only then
        Parse.runsOneOfNext
          (() => Parse.one "a number" number)
          (() => negative self)
          [() => brackets self] _ _ _
          (notNumber "(" open _ isOpen)
          (Parse.runsOneOfNext
            (() => negative self)
            (() => brackets self)
            [] _ _ _
            (Parse.declinesBind _ (_ => self()) _ (notKey "-" "(" open _ isOpen byComputing))
            (Parse.runsOneOfFirst (() => brackets self) [] _ _ _ run))
