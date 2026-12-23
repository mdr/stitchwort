-- expect-error: E-ABILITY
-- A lambda for a parameter that is a plain function can't use an ability,
-- however many its caller has.
import Std (Nat, List, Option, Fail)

def checked (n: Nat): {Fail} Nat := n

-- `List.map`'s function may use the caller's abilities, so `map` is suggested.
def traversed (ns: List Nat): {Fail} (List Nat) := ns.traverse (n => checked n)

def twice (f: Nat → Nat) (n: Nat): Nat := f (f n)

def doubled (n: Nat): {Fail} Nat := twice (m => checked m) n

-- Here `map` would give a list of options, not an option of a list.
def optional (ns: List Nat): {Fail} (Option (List Nat)) := ns.traverse (n => some (checked n))
