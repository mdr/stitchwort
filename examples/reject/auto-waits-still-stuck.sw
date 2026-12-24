-- expect-error: E-AUTO-STUCK
-- The instance the proposition mentions is found, and the proof is still
-- not decided: the count asked for isn't known (SW-8061).
namespace AutoWaitsStuck

import Std (auto)

interface Given (a: Type) = { kinds: List Nat }

instance Given.nat: Given Nat := { kinds = [1] }

instance Given.pair [auto left: Given a] [auto right: Given b]: Given (a, b) := { kinds = left.kinds ++ right.kinds }

type Written (input: Type) = { text: Text, given: Given input }

def Written.count (written: Written input): Nat := written.given.kinds.length

def written [auto given: Given input] (text: Text): Written input := { text, given }

type Checked (input: Type) = { written: Written input, wanted: Nat }

def checked (written: Written input) (wanted: Nat) [auto fits: written.count = wanted]: Checked input :=
  { written, wanted }

def double (wanted: Nat): Checked (Nat, Nat) := checked (written "b") wanted
