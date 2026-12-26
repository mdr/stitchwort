-- A `match` on several things, of which one is only there to be found once an
-- earlier one is known: a hypothesis tests `d == 61` only for `Standard`. It
-- is then made as the same matches nested in each other (SW-8587).
import Std (Option)

type Alphabet = | Standard | UrlSafe

def last (alphabet: Alphabet) (c d: Nat): Option Nat := match alphabet with
  | UrlSafe => None
  | Standard => if d == 61 then (if c == 61 then Some 1 else Some 2) else None

theorem together ∀ (alphabet: Alphabet) (c d out: Nat) (reads: last alphabet c d = Some out): 1 ≤ out :=
  match alphabet, pad: d == 61, one: c == 61 with
    | Standard, True, True => rewrite <- Option.someInjective reads
    | Standard, True, False => rewrite <- Option.someInjective reads

def second (c d: Nat): Option Nat := if d == 61 then (if c == 61 then Some 1 else Some 2) else None

def through (alphabet: Alphabet) (c d: Nat): Option Nat := match alphabet with
  | UrlSafe => if c == 7 then Some 3 else None
  | Standard => second c d

-- Each is found only in some of the arms.
theorem throughBoth ∀ (alphabet: Alphabet) (c d out: Nat) (reads: through alphabet c d = Some out): 1 ≤ out :=
  match alphabet, pad: d == 61, one: c == 61, seven: c == 7 with
    | Standard, True, True, _ => rewrite <- Option.someInjective reads
    | Standard, True, False, _ => rewrite <- Option.someInjective reads
    | UrlSafe, _, _, True => rewrite <- Option.someInjective reads

def either (alphabet: Alphabet) (d: Nat): Option Nat := match alphabet with
  | UrlSafe => if d == 61 then Some 3 else Some 4
  | Standard => if d == 61 then Some 1 else Some 2

-- An arm for every value of the first is in each arm of the outer `match`, and
-- isn't warned of where one before it leaves it nothing.
theorem eitherWay ∀ (alphabet: Alphabet) (d out: Nat) (reads: either alphabet d = Some out): 1 ≤ out :=
  match alphabet, pad: d == 61 with
    | Standard, True => rewrite <- Option.someInjective reads
    | UrlSafe, True => rewrite <- Option.someInjective reads
    | _, True => rewrite <- Option.someInjective reads
    | Standard, False => rewrite <- Option.someInjective reads
    | UrlSafe, False => rewrite <- Option.someInjective reads
