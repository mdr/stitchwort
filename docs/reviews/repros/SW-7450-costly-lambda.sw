-- SW-7450 second review, N1: the goal holds `ignore True (u => f22 Leaf)`.
-- The call steps at once to `0` and drops its argument, a lambda whose body
-- takes about 10 * 2^22 steps to evaluate (each `f` applies the one before
-- twice). Read back folded, the kernel forces the call and never enters the
-- lambda (4,206 steps for `pick`); read back as written it writes the
-- lambda out, which evaluates its body (41,947,264 steps, 855 ms). The term
-- is small, so a fallback on size alone never ran, and with 30 levels in
-- place of 22 the default step limit would be passed. The same type on a
-- hypothesis took substitution 167,776,716 steps from SW-7434 on (4,564
-- before). Now a read-back as written has an allowance of 2 million steps,
-- and past it the value is read back folded, so this checks.

namespace Probe
type T = | Leaf | Node (l: T) (r: T)
def ignore: Bool -> (Nat -> T) -> Nat
  | True, t => 0
  | False, t => 1
type Big (k: Nat) = | MkBig (n: Nat)
def pick (v: Bool): Big (((f0: T -> T) => ((f1: T -> T) => ((f2: T -> T) => ((f3: T -> T) => ((f4: T -> T) => ((f5: T -> T) => ((f6: T -> T) => ((f7: T -> T) => ((f8: T -> T) => ((f9: T -> T) => ((f10: T -> T) => ((f11: T -> T) => ((f12: T -> T) => ((f13: T -> T) => ((f14: T -> T) => ((f15: T -> T) => ((f16: T -> T) => ((f17: T -> T) => ((f18: T -> T) => ((f19: T -> T) => ((f20: T -> T) => ((f21: T -> T) => ((f22: T -> T) => ignore True ((u: Nat) => f22 Leaf)) ((x: T) => f21 (f21 x))) ((x: T) => f20 (f20 x))) ((x: T) => f19 (f19 x))) ((x: T) => f18 (f18 x))) ((x: T) => f17 (f17 x))) ((x: T) => f16 (f16 x))) ((x: T) => f15 (f15 x))) ((x: T) => f14 (f14 x))) ((x: T) => f13 (f13 x))) ((x: T) => f12 (f12 x))) ((x: T) => f11 (f11 x))) ((x: T) => f10 (f10 x))) ((x: T) => f9 (f9 x))) ((x: T) => f8 (f8 x))) ((x: T) => f7 (f7 x))) ((x: T) => f6 (f6 x))) ((x: T) => f5 (f5 x))) ((x: T) => f4 (f4 x))) ((x: T) => f3 (f3 x))) ((x: T) => f2 (f2 x))) ((x: T) => f1 (f1 x))) ((x: T) => f0 (f0 x))) ((x: T) => x)) := match v with
  | True => MkBig 0
  | False => MkBig 1

