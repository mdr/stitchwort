-- expect-error: E-REFL
-- A parameter a hypothesis gives, `f xs = Ok n`, is taken from the side
-- that computes, though numbers can be compared: whichever way round the
-- equation is, inside a constructor, a pair or a record, several at once,
-- and where a second hypothesis about it is then a check (SW-7915).
import Std (List, Nat, Option, Result)

type Summary = { count: Nat, first: Nat }

def summary (xs: List Nat): Result Summary Nat := match xs with
  | [] => Err 0
  | [x, ..rest] => Ok { count = rest.length + 1, first = x * 1000 + 7 }

def ends (xs: List Nat): Option (Nat, Nat) := match xs with
  | [x, y] => Some (x + 500, y + 600)
  | _ => None

theorem inARecord ∀ (xs: List Nat) (count first: Nat)
    (h: summary xs = Ok { count = count, first = first }):
    first = 0 :=
  byComputing

theorem inAPair ∀ (xs: List Nat) (x y: Nat) (h: ends xs = Some (x, y)): x = y := byComputing

theorem otherWayRound ∀ (xs: List Nat) (x y: Nat) (h: Some (x, y) = ends xs): x = y := byComputing

theorem alone ∀ (n: Nat) (xs: List Nat) (h: n = xs.length + 900): n = 900 := byComputing

theorem twice ∀ (xs ys: List Nat) (n: Nat) (h: xs.length + 700 = n) (k: ys.length + 701 = n): xs = ys := byComputing

theorem usedByTheCall ∀ (xs: List Nat) (n: Nat) (h: xs.length + n = n + 1): n = 0 := byComputing

theorem anotherConstructor ∀ (xs: List Nat) (e: Nat) (h: summary xs = Err e): e = 1 := byComputing

-- `c` counts: `a = 1` alone is smaller than `b = 1` with `c = 1`.
theorem smallestWhole ∀ (a b c: Nat) (h: b = c): a = c := byComputing
