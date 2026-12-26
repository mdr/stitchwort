-- `law`'s first lambda needs `b`, which only the second one says, and the
-- second is checked where it is only if the lambda inside it is held for
-- `step`'s own expected type. With the inner one left to the outermost
-- application instead, the first lambda is checked again too soon and refused.
-- So an application that fails that way is elaborated once more, holding the
-- inner ones (`waiting_for_the_outermost`). (SW-8584)
import Std (Nat, Pair)

def Shape (b: Bool): Type := match b with
  | True => (Nat, Nat)
  | False => Nat

type Tag (b: Bool) = { at: Nat }

type Out (b c: Bool) (e: Nat) = { out: Nat }

def step [b c: Bool] (extra: Nat → Nat) (g: Shape c → Tag b): Out b c (extra 5) := { out = 1 }

def given (n: Nat): Tag True := { at = n }

theorem law ∀ [b: Bool] (h: Shape b → Nat) (f: Nat → Out b True 10) (n: Nat): n = n := byComputing

theorem use ∀ (n: Nat): n = n := law (s => s.fst) (n => step (k => k * 2) (s => given s.fst)) n
