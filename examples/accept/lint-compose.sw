-- expect-warning: L-COMPOSE
-- A lambda that is a function composition, `x => g (f x)`, is `g ∘ f`: the
-- lint `compose` (a hint) says so, and its fix writes the operator. The
-- deeper `x => h (g (f x))` is `h ∘ g ∘ f`. A lambda left alone: one whose
-- parameter has a written type, one that uses it again after the calls
-- (`x => g (f x) + x`), one whose side is a method call on it
-- (`x => g (x.max 3)`), and `x => f x`, which is eta.
import Std (List, Nat, Text)

def double (n: Nat): Nat := n * 2

def inc (n: Nat): Nat := n + 1

def bumped (xs: List Nat): List Nat := xs.map (n => double (inc n))

def bumpedTwice (xs: List Nat): List Nat := xs.map (n => double (double (inc n)))

def lengths (xs: List Text): List Nat := xs.map (t => Text.length (Text.trim t))

def both (f g: Nat → Nat): Nat → Nat := x => f (g x)

def eta (xs: List Nat): List Nat := xs.map (n => double n)

def typed (xs: List Nat): List Nat := xs.map ((n: Nat) => double (inc n))

def reused (xs: List Nat): List Nat := xs.map (n => double (inc n) + n)

def called (xs: List Nat): List Nat := xs.map (n => inc (n.max 3))
