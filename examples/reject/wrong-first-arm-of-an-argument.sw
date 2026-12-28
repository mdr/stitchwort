-- expect-error: E-TYPE-MISMATCH
-- The argument of `f` is run before the call, and then its type is the one its
-- first arm gives. That arm is the wrong one, as `f` takes a `Nat`: it is
-- reported, and the others aren't blamed for not being lists (SW-8929).
import Std (List, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

def twice (n: Nat): {Ask} Nat := Ask.ask () + n

def at2 (h: Nat → {e} Nat): {e} Nat := h 2

def named (f: Nat → Nat) (xs: List Nat) (n: Nat): {Ask} Nat :=
  f
    (match n with
      | 0 => xs
      | 1 => at2 (x => x + 1)
      | 2 => twice n
      | _ => f n)

-- What a computed function takes isn't read off a signature.
def computed (c: Bool) (f: Nat → Nat) (xs: List Nat) (n: Nat): {Ask} Nat :=
  (if c then f else f) (if n < 3 then xs else twice n)

-- With another mistake among the arms.
def two (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  f
    (match n with
      | 0 => "a"
      | 1 => at2 (x => x + 1)
      | 2 => n.nope
      | _ => twice n)

-- A name that isn't in scope ends the check before the inner `match` is run, so
-- what was found in its arms before that is kept.
def ended (c: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  f
    (if c then
       match (if c then twice else twice) n with
         | 0 => f "ended"
         | _ => n.nope
     else if nothing then twice 1
     else 2)
