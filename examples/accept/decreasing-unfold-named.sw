-- `rootFrom.unfold`, with `rootFrom` a definition of the module, is
-- `rootFrom`'s equation and nothing else: it doesn't make `rootFromDone`
-- depend on every `.unfold` of the module. So `searchFrom`, which uses
-- `rootFromDone` and has an equation of its own, isn't checked together
-- with it as if the two called each other, which `decreasing` would
-- refuse (SW-5954).

import Std (Bool, Eq, Nat)

def rootFrom (bound i: Nat): Nat
    decreasing bound - i
:=
  if Nat.leq (i + 1) bound then rootFrom bound (i + 1) else i

theorem rootFromDone ∀ (bound i: Nat) (done: Nat.leq (i + 1) bound = False): rootFrom bound i = i :=
  rewrite rootFrom.unfold bound i, done

def searchFrom (bound i: Nat): Nat
    decreasing bound - i
:=
  let _ := rootFromDone
  if Nat.leq (i + 1) bound then searchFrom bound (i + 1) else i

theorem searchFromDone ∀ (bound i: Nat) (done: Nat.leq (i + 1) bound = False): searchFrom bound i = i :=
  rewrite searchFrom.unfold bound i, done

test "searchFrom" := searchFrom 10 3 == 10
test "rootFrom" := rootFrom 4 9 == 9
