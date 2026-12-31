-- expect-error: E-AUTO-FALSE
-- Each update is first checked with the type its record has, and the message
-- of that try shows `hole`, or `broken`. It is dropped, since the update may
-- change the type, so neither declaration waits for them, and the real error
-- of each is reported (SW-8095).
namespace UpdateMarks

import Std (Fin)

type Box (a: Type) = { value: a, count: Nat }

def hole: Nat := ?

def broken: Nat := "text"

def small (n: Nat) [auto fits: n ≤ 3]: Nat := n

def waits (box: Box (Fin (hole + 1))) (t: Text): Nat :=
  let other := { box | value = t }
  small 7 + other.count

def uses (box: Box (Fin (broken + 1))) (t: Text): Nat :=
  let other := { box | value = t }
  small 7 + other.count
