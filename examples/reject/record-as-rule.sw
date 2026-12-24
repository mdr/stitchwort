-- expect-error: E-ARITY
--| A record that is a proposition, given by its name where a function to
--| `Prop` is wanted: the note writes the function.
namespace RecordAsRule

import Std (List, Nat)

type Desk = { rooms: List Nat }

type Fair (desk: Desk): Prop = {
  few: desk.rooms.length ≤ 3,
  some: desk.rooms ≠ []
}

type Between (low high: Nat): Prop = { above: low ≤ high }

def Always (rule: Desk → Prop): Prop := ∀ (desk: Desk) => rule desk

def one: Prop := Always Fair

def two: Nat → Nat → Prop := Between

def written: Prop := Always (desk => Fair desk)
