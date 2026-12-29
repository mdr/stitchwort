-- expect-error: E-STD-NAMESPACE
-- So would a type with fields: the error is at the type, not at a field
-- (SW-7786).
import Std (Nat)

type Std = { size: Nat, name: Text }
