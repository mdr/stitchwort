-- expect-error: E-UNKNOWN-NAME
-- `Row n` where `n` isn't declared: the error is about `n`, though `Row` is the name of the type's constructor too (SW-8953).
import Std (Nat, Text)

type Row (width: Nat) = new Nat

theorem notDeclared ∀ (row: Row n): n = n := byComputing

theorem declared ∀ [n: Nat] (row: Row n): n = n := byComputing

theorem wrongType ∀ (row: Row "a"): 1 = 1 := byComputing
