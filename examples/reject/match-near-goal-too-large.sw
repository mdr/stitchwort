-- expect-error: E-TYPE-MISMATCH
-- A `match` on a call that the goal has with another argument, in a goal too
-- large to read back (65,535 parts): what is said is only which test comes next,
-- since the call may be further on (SW-8856).
import Std (Bool, Eq, Nat)

type Tree = | Tip (n: Nat) | Both (left: Tree) (right: Tree)

def busy (day spare: Nat): Bool := match day with
  | Zero => False
  | Succ before => busy before (spare + 1)

opaque def Fine (tree: Tree) (n: Nat): Prop := n = n

def Says (busy: Bool) (tree: Tree) (n: Nat): Prop := if busy then n = n else Fine tree n

theorem wrong ∀ (n m: Nat):
    let t0 := Tip n
    let t1 := Both t0 t0
    let t2 := Both t1 t1
    let t3 := Both t2 t2
    let t4 := Both t3 t3
    let t5 := Both t4 t4
    let t6 := Both t5 t5
    let t7 := Both t6 t6
    let t8 := Both t7 t7
    let t9 := Both t8 t8
    let t10 := Both t9 t9
    let t11 := Both t10 t10
    let t12 := Both t11 t11
    let t13 := Both t12 t12
    let t14 := Both t13 t13
    let t15 := Both t14 t14
    Says (busy n (m + 5)) t15 n :=
  match busy n m with
    | True => n
    | False => n
