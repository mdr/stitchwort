-- A number times a sum that has a folded `decreasing` call in it is read
-- through to the number the call gives, as the sum it stands for is, though
-- it isn't taken apart (SW-9455).
import Std (Nat)

def two (n: Nat): Nat
    decreasing n
:=
  match n with
    | 0 => 2
    | Succ m => two m

def isThree (n: Nat): Nat := match n with
  | 3 => 10
  | 7 => 11
  | _ => 20

-- As values on open terms, which the differential test computes with both
-- evaluators.
def firstOf (a n: Nat): Nat := 1 + 3 * (a * a + two 0) + n

def secondOf (a n: Nat): Nat := n + 3 * (a * a + two 0)

def nestedOf (a: Nat): Nat := 2 * (3 * (a * a + two 0))

def matchedOf (a: Nat): Nat := isThree (1 + 4 * (a * a + two 0))

def largeOf (a: Nat): Nat := 2.pow 64 * (a * a + two 0)

def numberOf (a: Nat): Nat := 5 * two a

theorem matched ∀ (a: Nat): isThree (1 + 4 * (a * a + two 0)) = 20 := byComputing

theorem alone ∀ (a: Nat): 3 * (a * a + two 0) = 6 + 3 * (a * a) := byComputing

theorem first ∀ (a n: Nat): 1 + 3 * (a * a + two 0) + n = 7 + (3 * (a * a) + n) := byComputing

theorem second ∀ (a n: Nat): n + 3 * (a * a + two 0) = 6 + (n + 3 * (a * a)) := byComputing

theorem inside ∀ (a n: Nat): 1 + (a * a + 2 * (a * a + two 0)) + n = 5 + (3 * (a * a) + n) := byComputing

theorem nested ∀ (a: Nat): 2 * (3 * (a * a + two 0)) = 12 + 2 * (3 * (a * a)) := byComputing

theorem large ∀ (a: Nat): 2.pow 64 * (a * a + two 0) = 2.pow 65 + 2.pow 64 * (a * a) := byComputing
