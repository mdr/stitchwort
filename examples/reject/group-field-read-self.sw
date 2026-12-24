-- expect-error: E-MUTUAL-CONSTRUCTOR
-- A record that mentions itself can't read a field of one of its own values
-- in a field's type: `other.label` needs `Tree` finished (SW-7933). (A field
-- may mention an earlier field of the same value, `label` here, by name.)
import Std (List, Nat)

type Tree = { label: Nat, kids: List Tree, other: Tree, ok: other.label = label }
