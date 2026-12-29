-- An implicit record that a lemma's conclusion only gives to a predicate,
-- `Reads input …`, is taken from the call expected, though both unfold: also
-- where the rest of that call is written with other names, or the predicate has
-- a name of its own (SW-3271).
import Std (Char, List, Option, Text)

--| A source of characters kept as an `s`.
type Input (s: Type) = { items: s → List Char, first: s → Option (Char, s) }

def Input.ofText: Input Text := {
  items = at => at.toList,
  first = at =>
    match at.toList with
      | [] => None
      | [char, ..rest] => Some (char, Text.fromList rest)
}

ability Next where
  next: (Char → Bool) → {Next} Option Char

def run (input: Input s) (start: s) (parser: () → {Next} a): (a, s) :=
  let go: s → (a, s) :=
    handle parser() with
      | return value => at => (value, at)
      | Next.next passes, k => at =>
        match input.first at with
          | Some (char, rest) => if passes char then k (Some char) rest else k None at
          | None => k None at
  go start

def Reads (input: Input s) (parser: () → {Next} a) (spec: a → Prop): Prop :=
  ∀ (start after: s) (value: a) => run input start parser = (value, after) → spec value

def Passes (passes: Char → Bool) (value: Option Char): Prop := ∀ (char: Char) => value = Some char → passes char = True

theorem readsNext ∀ [input: Input s] (passes: Char → Bool): Reads input (() => Next.next passes) (Passes passes) :=
  start after value ran char is => cases

theorem readsWeaker ∀ [input: Input s] [parser: () → {Next} a] [spec other: a → Prop]
    (reads: Reads input parser spec) (weaker: ∀ (value: a) => spec value → other value):
    Reads input parser other :=
  start after value ran => weaker value (reads start after value ran)

def letter: {Next} Option Char := Next.next Char.isAsciiLetter
def IsLetter (value: Option Char): Prop := ∀ (char: Char) => value = Some char → char.isAsciiLetter = True
def ReadsText (parser: () → {Next} a) (spec: a → Prop): Prop := Reads Input.ofText parser spec

theorem asWritten: Reads Input.ofText (() => Next.next Char.isAsciiLetter) (Passes Char.isAsciiLetter) :=
  readsNext Char.isAsciiLetter

theorem otherNames: Reads Input.ofText (() => letter) IsLetter := readsNext Char.isAsciiLetter

theorem named: ReadsText (() => letter) IsLetter := readsNext Char.isAsciiLetter

theorem inACall: Reads Input.ofText (() => letter) (value => Unit) :=
  readsWeaker (readsNext Char.isAsciiLetter) (value is => Trivial)
