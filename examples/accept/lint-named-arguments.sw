-- expect-warning: L-NAMED-ARGUMENTS
-- A call passing two or more `Nat`, `Int` or `Bool` literals by position
-- says nothing about what they are: the lint `named-arguments` is a hint,
-- and its fix names them with the callee's parameter names, the same term
-- (every hash is kept). Arguments that aren't literals stay positional.
import Std (Bool, Int, List, Nat)

def window (items: List Nat) (atLeast atMost: Nat) (loop: Bool): Nat := if loop then items.length + atLeast else atMost

def shifted (offset scale: Int): Int := offset * scale

def readWindow (items: List Nat): Nat := window items 1 3 False

def readShift: Int := shifted (-2) 5
