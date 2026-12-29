-- `cases` splits `if h: a && b` where both are calls, and a record keeps what
-- `h` says of one or both: the proofs in the record follow the test
-- (SW-7792, SW-7815). So does a test of
-- several calls in a pair, a list, or `all` of one.
import Std (Bool, List, Nat, Option)

def isSmall (n: Nat): Bool := n < 10

def isOdd (n: Nat): Bool := n % 2 == 1

type SmallOdd = {
  value: Nat,
  small: isSmall value = True,
  odd: isOdd value = True
}

def SmallOdd.ofNat (n: Nat): Option SmallOdd :=
  if h: isSmall n && isOdd n then Some { value = n, small = h.left, odd = h.right } else None

theorem SmallOdd.ofNatValue ∀ (n: Nat) (s: SmallOdd) (found: SmallOdd.ofNat n = Some s): s.value = n := cases

theorem SmallOdd.ofNatOdd ∀ (n: Nat) (s: SmallOdd) (found: SmallOdd.ofNat n = Some s): isOdd n = True := cases

theorem SmallOdd.ofNatBig ∀ (n: Nat) (big: isSmall n = False): SmallOdd.ofNat n = None := cases

type Both = { value: Nat, ok: (isSmall value && isOdd value) = True }

def Both.ofNat (n: Nat): Option Both := if h: isSmall n && isOdd n then Some { value = n, ok = h } else None

theorem Both.ofNatValue ∀ (n: Nat) (s: Both) (found: Both.ofNat n = Some s): s.value = n := cases

type Pair (odd: Bool) = {
  value: Nat,
  ok: (isSmall value, isOdd value) = (True, odd)
}

def Pair.ofNat (n: Nat) (odd: Bool): Option (Pair odd) :=
  if h: (isSmall n, isOdd n) = (True, odd) then Some { value = n, ok = h } else None

theorem Pair.ofNatValue ∀ (n: Nat) (odd: Bool) (s: Pair odd) (found: Pair.ofNat n odd = Some s): s.value = n := cases

type Listed = { value: Nat, ok: [isSmall value, isOdd value] = [True, True] }

def Listed.ofNat (n: Nat): Option Listed :=
  if h: [isSmall n, isOdd n] = [True, True] then Some { value = n, ok = h } else None

theorem Listed.ofNatValue ∀ (n: Nat) (s: Listed) (found: Listed.ofNat n = Some s): s.value = n := cases

type AllSmall = { value: List Nat, ok: value.all isSmall = True }

def AllSmall.ofList (xs: List Nat): Option AllSmall :=
  if h: xs.all isSmall && !(xs.any isOdd) then Some { value = xs, ok = h.left } else None

theorem AllSmall.ofTwo ∀ (x y: Nat) (s: AllSmall) (found: AllSmall.ofList [x, y] = Some s): s.value = [x, y] := cases
