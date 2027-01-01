-- What reading the files promises to the theorems: a problem names no shift
-- twice, and a rota is about the problem's own shifts and people.
namespace Rota.Reading
import Rota (..)
import Rota (Read)
import Rota.Check (..)
import Rota.Checked (checkExact, distinctOfPairs)
import Rota.Made (..)
import Rota.Main (..)
import Rota.Plan (Stuck)
import Rota.Proofs (..)
import Rota.Read (..)
import Rota.Spec (..)
import Std (Either, List, Nat, Option, Parse, Result, Text)

theorem pairsFilterMap ∀ (f: a → Option b) (xs: List a) (one other: b)
    (pair: (one, other) ∈ (xs.filterMap f).pairs):
    ∃ (x y: a) => (x, y) ∈ xs.pairs ∧ f x = Some one ∧ f y = Some other :=
  match xs with
    | [x, ..rest] =>
      match is: f x with
        | None =>
          let (a, b, among, facts) := pairsFilterMap f rest one other pair
          (a, b, (List.memPairsCons _ _ _ _).backward (Inr among), facts)
        | Some first =>
          match (List.memPairsCons _ _ _ _).forward pair with
            | Inl (same, later) =>
              let (y, isIn, gives) := (List.memFilterMap _ _ _).forward later
              (x, y, (List.memPairsCons _ _ _ _).backward (Inl (byComputing, isIn)), (rewrite same then is), gives)
            | Inr further =>
              let (a, b, among, facts) := pairsFilterMap f rest one other further
              (a, b, (List.memPairsCons _ _ _ _).backward (Inr among), facts)

theorem indexesGrow ∀ (start: Nat) (xs: List a) (one other: (Nat, a))
    (pair: (one, other) ∈ (List.withIndexFrom start xs).pairs):
    one.fst < other.fst :=
  match xs with
    | [x, ..rest] =>
      match (List.memPairsCons _ _ _ _).forward pair with
        | Inl (same, later) =>
          let after := List.memWithIndexFromLe (Succ start) rest other later
          rewrite same then arithmetic
        | Inr further => indexesGrow (Succ start) rest one other further

theorem lineRead ∀ (from: Numbered Text) (outcome: Result a Text) (entry: Numbered a)
    (gives: (match outcome with
      | Err message => (Left { line = from.line, message }: Either Mistake (Numbered a))
      | Ok item => Right { line = from.line, item }).right
      = Some entry):
    from.line = entry.line :=
  cases outcome

theorem lineNumbered ∀ (index: Nat) (c d: Bool) (text: Text) (entry: Numbered Text)
    (gives: (if c then if d then Some { line = index + 1, item = text } else None else None) = Some entry):
    index + 1 = entry.line :=
  cases c, d

-- The entries come in the order of their lines.
theorem linesGrow ∀ (input: Text) (parser: () → {Parse Char} a) (one other: Numbered a)
    (pair: (one, other) ∈ (eachEntry input parser).snd.pairs):
    one.line < other.line :=
  rewrite List.partitionMapFilters _ _ at pair then
    let (x, y, near, isOne, isOther) := pairsFilterMap _ _ one other pair
    let (i, j, far, wasX, wasY) := pairsFilterMap _ _ x y near
    let grow := indexesGrow 0 input.lines i j far
    arithmetic [
      lineRead _ _ one isOne,
      lineRead _ _ other isOther,
      lineNumbered _ _ _ i.snd x wasX,
      lineNumbered _ _ _ j.snd y wasY
    ]

theorem flatMapEmpty ∀ (f: a → List b) (xs: List a) (none: (xs.flatMap f).isEmpty) (x: a)
    (isIn: x ∈ xs):
    (f x).isEmpty :=
  match xs with
    | [first, ..rest] =>
      let (here, later) := (emptyParts _ _).forward none
      match isIn with
        | Inl same => rewrite <- same then here
        | Inr among => flatMapEmpty f rest later x among

theorem noRepeat ∀ (same: a → a → Bool) (describe: a → Text) (entries: List (Numbered a))
    (none: (repeated same describe entries).isEmpty) (one other: Numbered a)
    (oneIn: one ∈ entries)
    (otherIn: other ∈ entries)
    (earlier: one.line < other.line):
    same one.item other.item = False :=
  let mistakes: Numbered a → List Mistake := entry =>
    (entries.find (other => other.line < entry.line && same other.item entry.item)).toList.map (earlier =>
      { line = entry.line, message = "${describe entry.item} is already on line ${earlier.line}" })
  let quiet := flatMapEmpty mistakes entries none other otherIn
  match none: entries.find (earlier => earlier.line < other.line && same earlier.item other.item) with
    | None =>
      let not := List.findNoneFails _ _ none one oneIn
      let before: (one.line < other.line) = True := earlier
      (rewrite before at not then not)

theorem okOnly ∀ (c: Bool) (bad: List Mistake) (good found: a)
    (read: (if !c then Err bad else Ok good) = Ok found):
    c = True ∧ good = found :=
  cases c

def shiftIn: Numbered Entry → Option Shift := match some | { item = ShiftEntry shift, .. } => shift

theorem accepted ∀ (input: Text) (problem: Problem)
    (read: Read.problem input = Ok problem):
    (repeated Entry.sameAs Entry.label (eachEntry input entry).snd).isEmpty
      ∧ problem.shifts = (eachEntry input entry).snd.filterMap shiftIn :=
  match both: eachEntry input entry with
    | (unread, entries) =>
      rewrite both at read then
        let (clean, same) := okOnly _ _ _ _ read
        let (_, others) := (emptyParts _ _).forward clean
        let (once, _) := (emptyParts _ _).forward others
        (once, (rewrite both, <- same))

theorem problemOnce ∀ (input: Text) (problem: Problem)
    (read: Read.problem input = Ok problem):
    problem.shifts.Distinct :=
  let entries := (eachEntry input entry).snd
  let (quiet, are) := accepted input problem read
  rewrite are then
    distinctOfPairs _ (one other pair =>
      same =>
        let (x, y, near, isOne, isOther) := pairsFilterMap shiftIn entries one other pair
        let (xIn, yIn) := List.memPairs _ _ near
        let differ := noRepeat Entry.sameAs Entry.label entries quiet x y xIn yIn (linesGrow input entry x y near)
        match x, y with
          | { item = ShiftEntry a, .. }, { item = ShiftEntry b, .. } =>
            let alike: a = b := rewrite Option.someInjective isOne, Option.someInjective isOther, same
            let whole: { a | needs = b.needs } = b := rewrite alike
            let yes: ({ a | needs = b.needs } == b) = True := whole
            (rewrite yes at differ then cases))

theorem rotaKnown ∀ (problem: Problem) (input: Text) (rota: Rota)
    (read: Read.rota problem input = Ok rota) (duty: Duty)
    (isIn: duty ∈ rota):
    duty.shift ∈ problem.shifts ∧ duty.person ∈ problem.people :=
  match both: eachEntry input team with
    | (unread, teams) =>
      rewrite both at read then
        let (_, same) := okOnly _ _ _ _ read
        rewrite <- same at isIn then
          let (line, among, inside) := List.memFlatMap.forward isIn
          let (numbered, _, is) := List.memMapElim _ _ _ among
          rewrite <- is at inside then
            match shift: problem.shifts.find (sameShift numbered.item.fst) with
              | Some found =>
                let (name, _, given) := List.memFlatMap.forward inside
                match person: problem.people.find (.name == name) with
                  | Some who =>
                    match given with
                      | Inl this =>
                        rewrite <- this then ((List.findSome _ _ _ shift).right, (List.findSome _ _ _ person).right)
                      | Inr no => cases

-- A rota that `make` answers with, for a problem read from a file, keeps every rule.
theorem makeFile ∀ (input: Text) (problem: Problem)
    (read: Read.problem input = Ok problem)
    (rota: Rota) (of: Nat)
    (made: problem.make = Fairest rota of):
    Keeps problem rota :=
  makeKeeps problem (problemOnce input problem read) rota of made

-- When `make` says that there is no rota for a problem read from a file, there is none.
theorem noneFile ∀ (input: Text) (problem: Problem)
    (read: Read.problem input = Ok problem) (stuck: Option Stuck)
    (made: problem.make = NoRota stuck) (rota: Rota):
    ¬Keeps problem rota :=
  makeNone problem (problemOnce input problem read) stuck made rota

-- `check` finds nothing wrong with a rota read from a file exactly when it
-- keeps every rule.
theorem checkFile ∀ (problem: Problem) (input: Text) (rota: Rota)
    (read: Read.rota problem input = Ok rota):
    problem.broken rota = [] ↔ Keeps problem rota :=
  let exact := checkExact problem rota (rotaKnown problem input rota read)
  { forward = none => exact.forward none, backward = keeps => (exact.backward keeps).read }
