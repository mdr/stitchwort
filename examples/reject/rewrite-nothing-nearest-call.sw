-- expect-error: E-REWRITE-NOTHING
-- The goal is too large to print whole, so the message shortens it with `…`,
-- and the call `g a b` the rule looks for is nowhere in the text that's left.
-- A note shows the nearest call to it, which differs in one argument.
import Std (Nat)

theorem nearest (g: Nat → Nat → Nat) (a: Nat) (b: Nat) (c: Nat) (h: g a b = c):
    g (g (g (g (g (g (g (g (g (g (g (g a a) a) a) a) a) a) a) a) a) a) a) (g (g (g (g (g (g (g (g (g (g (g a c) a) a) a) a) a) a) a) a) a) (g (g (g (g (g (g (g a c) a) a) a) a) a) a)) = g (g (g (g (g (g (g (g (g (g (g (g a a) a) a) a) a) a) a) a) a) a) a) (g (g (g (g (g (g (g (g (g (g (g a c) a) a) a) a) a) a) a) a) a) (g (g (g (g (g (g (g a c) a) a) a) a) a) c)) :=
  rewrite h
