-- A law's record left out, where the goal is written without it: the proof given
-- to the law says which record it is (SW-8485).
import Std (List, Nat, Option, Text)

type Condition (row: Type) = { sql: Text, truth: row → Option Bool }

def Condition.holds (condition: Condition row) (r: row): Bool := match condition.truth r with
  | Some True => True
  | _ => False

def keep (condition: Condition row) (rows: List row): List row := rows.filter (r => condition.holds r)

theorem sqlOf ∀ [c: Condition Nat] [rows after: List Nat]
    (done: keep c rows = after)
    (named: "small" = c.sql):
    "small" = c.sql :=
  named

def small: Condition Nat := { sql = "small", truth = n => Some (n < 3) }

theorem fromProof ∀ (rows after: List Nat) (done: keep small rows = after): "small" = "small" := sqlOf done byComputing

-- A goal that names the record says it at once.
theorem fromGoal ∀ (rows after: List Nat) (done: keep small rows = after): "small" = small.sql := sqlOf done byComputing
