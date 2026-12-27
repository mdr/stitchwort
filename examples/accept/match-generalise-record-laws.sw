-- A `match` on a call that the goal has inside a record with laws, passed
-- whole to the helper of another `match`: the laws are about the call as it
-- was, so the goal is generalised with them taken out (SW-8720).
import Std (List, Nat, Option)

--| Something to write: why it is refused, what it does, and a law of the two.
type Write = {
  refused: Option Nat,
  apply: Nat → Option Nat,
  saves: ∀ (state after: Nat) => apply state = Some after → refused = None
}

def limit: Nat → Option Nat
  | 0 => None
  | Succ n => Some n

def add (n: Nat): Write := {
  refused = limit n,
  apply = state =>
    match limit n with
      | Some _ => None
      | None => Some (state + n),
  saves = state after =>
    match fit: limit n with
      | Some _ => cases
      | None => saved => byComputing
}

def nothing: Write := { refused = None, apply = Some, saves = _ _ _ => byComputing }

def Write.then (first second: Write): Write :=
  let refused := match first.refused with
    | Some why => Some why
    | None => second.refused
  {
    refused,
    apply = state =>
      match refused with
        | Some _ => None
        | None => (first.apply state).flatMap second.apply,
    saves = state after saved => match one: refused with | None => byComputing
  }

def Write.leaves (write: Write) (state: Nat): Nat := match write.apply state with
  | Some after => after
  | None => state

theorem refusedLeaves ∀ (n state: Nat):
    (nothing.then (add n)).leaves state = state ∨ (nothing.then (add n)).refused = None :=
  match fits: (nothing.then (add n)).refused with
    | None => Inr byComputing
    | Some _ => Inl byComputing

theorem unnamed ∀ (n state: Nat): (nothing.then (add n)).leaves state = state ∨ (nothing.then (add n)).refused = None :=
  match (nothing.then (add n)).refused with
    | None => Inr byComputing
    | Some _ => Inl byComputing

-- The equation is there too, and is about the call.
theorem withEquation ∀ (n state: Nat): (nothing.then (add n)).leaves state = state ∨ limit n = None :=
  match fits: (nothing.then (add n)).refused with
    | None => Inr fits
    | Some _ => Inl byComputing

-- Beside the record, in an equation of records.
theorem sameRecord ∀ (n: Nat): add n = add n ∧ (limit n = None ∨ (add n).refused ≠ None) := match fits: limit n with
  | None => (byComputing, Inl byComputing)
  | Some _ => (byComputing, Inr cases)

-- A law that holds by computing, in a type with a parameter, beside another
-- record's that proves something else.
type Checked (n: Nat) = { found: Option Nat, same: found = limit n }

type Two = { two: Nat, isTwo: two = 1 + 1 }

def checked (n: Nat): Checked n := { found = limit n, same = byComputing }

def times: (count: Nat) → (last: Checked n) → (step: Two) → Nat
  | 0, _, _ => 0
  | Succ count, last, step => step.two + times count last step

theorem lawsByComputing ∀ (n count: Nat):
    times count (checked n) { two = 2, isTwo = byComputing } = times count (checked n) { two = 2, isTwo = byComputing }
      ∧ (limit n = None ∨ (limit n).isSome) :=
  match limit n with
    | None => (byComputing, Inl byComputing)
    | Some _ => (byComputing, Inr byComputing)
