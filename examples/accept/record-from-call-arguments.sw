-- An implicit argument that is a record is read off a later argument's type,
-- where what the record says has already computed there: `holds` reads
-- `under n`'s `truth`, and no `holds` of an unknown record computes, but the
-- calls `?condition.holds r` and `(under n).holds r` say what it is (SW-8473).
import Std (List, Nat, Option, Result, Text)

type Condition (row: Type) = { sql: Text, truth: row → Option Bool }

def Condition.holds (condition: Condition row) (r: row): Bool := match condition.truth r with
  | Some True => True
  | _ => False

type Write (db: Type) = { apply: db → Result db Text }

def saved (rows: List row): Result (List row) Text := match rows with
  | [] => Err "none left"
  | _ => Ok rows

def delete (condition: Condition row): Write (List row) :=
  { apply = rows => saved (rows.filter (r => !(condition.holds r))) }

type Keeps (row: Type) (rule: List row → Prop): Prop = {
  kept: ∀ (rows after: List row) (before: rule rows) => rule after
}

theorem Keeps.delete ∀ [rule: List row → Prop] [condition: Condition row] [rows after: List row]
    (keeps: Keeps row rule) (before: rule rows)
    (done: (delete condition).apply rows = Ok after):
    rule after :=
  keeps.kept rows after before

def under (n: Nat): Condition Nat := { sql = "n < ${n}", truth = x => Some (x < n) }

theorem written ∀ (rule: List Nat → Prop) (n: Nat) (rows after: List Nat)
    (keeps: Keeps Nat rule) (before: rule rows)
    (done: (delete (under n)).apply rows = Ok after):
    rule after :=
  keeps.delete before done

-- Two in a row, and one whose type nothing expects.
theorem twice ∀ (rule: List Nat → Prop) (n: Nat) (rows middle after: List Nat)
    (keeps: Keeps Nat rule) (before: rule rows)
    (first: (delete (under n)).apply rows = Ok middle)
    (second: (delete { sql = "false", truth = _ => None }).apply middle = Ok after):
    rule after :=
  let kept := keeps.delete before first
  keeps.delete kept second
