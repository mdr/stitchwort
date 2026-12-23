-- expect-error: E-CASES
-- A false statement about a function written with `if h: … then`, whose
-- branch puts `h` in a proof field: `cases` splits on the condition as it
-- does where the statement is true (`examples/accept/cases-dependent-if.sw`),
-- and the case where it is false stays open (SW-7719).
namespace CasesDependentIfFalse

import Std (Nat, Option)

type Small = { value: Nat, fits: value ≤ 10 }

def Small.ofNat (n: Nat): Option Small := if h: n ≤ 10 then Some { value = n, fits = h } else None

theorem Small.ofNatTakes ∀ (n: Nat): (Small.ofNat n).map (.value) = Some n := cases
