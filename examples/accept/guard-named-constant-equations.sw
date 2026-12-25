-- A guard that compares with a constant behind a name (a definition, a field
-- of one, a call of no arguments) gives its function the equations and the
-- `match induct` that the constant written out gives it (SW-8430).
import Std (List, Nat)

type Limits = { most: Nat, least: Nat }

def small: List Nat := [1, 2, 3]

def limit: Nat := 40

def limits: Limits := { most = 30, least = 2 }

def fixed (): Nat := 7

def written: List Nat → Nat
  | xs if xs = [1, 2, 3] => 1
  | _ => 2

def named: List Nat → Nat
  | xs if xs = small => 1
  | _ => 2

def field: Nat → Nat
  | n if n = limits.most => 1
  | _ => 2

def called: Nat → Nat
  | n if n = fixed () => 1
  | _ => 2

def unequal: Nat → Nat
  | n if n ≠ limit => 1
  | _ => 2

def inIf (n: Nat): Nat := if n = limits.most then 1 else 2

def count: List Nat → Nat
  | [] => 0
  | xs if xs = small => 1
  | [n, ..rest] if n = limits.most => 1 + count rest
  | [_, ..rest] => count rest

-- `decreasing`: the equations go through `halvings.unfold`.
def halvings (n: Nat): Nat
    decreasing n
:=
  match n with
    | 0 => 0
    | m if m = limit => 7
    | Succ m => 1 + halvings (m / 2)

theorem writtenHolds ∀ (xs: List Nat) (h: xs = [1, 2, 3]): written xs = 1 := written.eq1 xs h

theorem namedHolds ∀ (xs: List Nat) (h: xs = small): named xs = 1 := named.eq1 xs h

theorem namedFails ∀ (xs: List Nat) (h: xs ≠ small): named xs = 2 := named.eq2 xs h

theorem namedRewritten ∀ (xs: List Nat) (h: xs = small): named xs + 1 = 2 := rewrite named.eq1 xs h

theorem fieldHolds ∀ (n: Nat) (h: n = limits.most): field n = 1 := field.eq1 n h

theorem calledHolds ∀ (n: Nat) (h: n = fixed ()): called n = 1 := called.eq1 n h

theorem unequalHolds ∀ (n: Nat) (h: n ≠ limit): unequal n = 1 := unequal.eq1 n h

theorem unequalFails ∀ (n: Nat) (h: n = limit): unequal n = 2 := unequal.eq2 n h

theorem inIfHolds ∀ (n: Nat) (h: n = limits.most): inIf n = 1 := rewrite h

theorem halvingsHolds ∀ (m: Nat) (nonZero: m ≠ 0) (h: m = limit): halvings m = 7 := halvings.eq2 m nonZero h

theorem countAtMost ∀ (xs: List Nat): count xs ≤ xs.length + 1 := match induct (count xs) with
  | eq1 => byComputing
  | eq2 xs notArm1 h => arithmetic
  | eq3 n rest notArm2 h ih => arithmetic
  | eq4 n rest notArm2 notArm3 ih => arithmetic
