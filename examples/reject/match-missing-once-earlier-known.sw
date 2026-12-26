-- expect-error: E-NONEXHAUSTIVE
-- A `match` made again as nested ones (accept/match-found-once-earlier-known.sw)
-- lacks a case that the hypotheses allow: the message lists it, and not
-- `Standard, False, _`, which they rule out, nor says that it may be impossible
-- (SW-8594).
import Std (Option)

type Alphabet = | Standard | UrlSafe

def last (alphabet: Alphabet) (c d: Nat): Option Nat := match alphabet with
  | UrlSafe => None
  | Standard => if d == 61 then (if c == 61 then Some 1 else Some 2) else None

theorem oneLess ∀ (alphabet: Alphabet) (c d out: Nat) (reads: last alphabet c d = Some out): 1 ≤ out :=
  match alphabet, pad: d == 61, one: c == 61 with | Standard, True, True => rewrite <- Option.someInjective reads

-- Two values of the first, each lacking one of its own.
def second (c d: Nat): Option Nat := if d == 61 then (if c == 61 then Some 1 else Some 2) else None

def through (alphabet: Alphabet) (c d: Nat): Option Nat := match alphabet with
  | UrlSafe => second d c
  | Standard => second c d

theorem eachLess ∀ (alphabet: Alphabet) (c d out: Nat) (reads: through alphabet c d = Some out): 1 ≤ out :=
  match alphabet, pad: d == 61, one: c == 61 with
    | Standard, True, True => rewrite <- Option.someInjective reads
    | UrlSafe, True, True => rewrite <- Option.someInjective reads

-- One value of the first has no arm at all.
theorem noStandard ∀ (alphabet: Alphabet) (c d out: Nat) (reads: through alphabet c d = Some out): 1 ≤ out :=
  match alphabet, pad: d == 61, one: c == 61 with
    | UrlSafe, True, True => rewrite <- Option.someInjective reads
    | UrlSafe, False, True => rewrite <- Option.someInjective reads
