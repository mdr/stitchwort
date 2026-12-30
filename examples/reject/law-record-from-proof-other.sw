-- expect-error: E-TYPE-MISMATCH
-- Beside `law-record-from-proof.sw`: the proof says a record whose text is
-- another than the goal's (SW-8485).
import Std (List, Nat, Option, Text)

type Condition (row: Type) = { sql: Text, truth: row → Option Bool }

def keep (condition: Condition row) (rows: List row): List row :=
  rows.filter (r => condition.truth r == Some True)

theorem sqlOf ∀ [c: Condition Nat] [rows after: List Nat] (done: keep c rows = after):
    c.sql = c.sql := byComputing

def large: Condition Nat := { sql = "large", truth = n => Some (n > 3) }

theorem fromProof ∀ (rows after: List Nat) (done: keep large rows = after): "small" = "small" :=
  sqlOf done
