-- An order of the program's own that is not the column's.
import Std (IO, List, Nat, Option, Result, Sql, Text)
import Std.Sql.Kind (TextKind)

type Severity = | Low | Medium | High

def Severity.name: (severity: Severity) → Text
  | Low => "low"
  | Medium => "medium"
  | High => "high"

def Severity.read: (text: Option Text) → Result Severity Sql.Wrong
  | Some "low" => Ok Low
  | Some "medium" => Ok Medium
  | Some "high" => Ok High
  | Some _ => Err Sql.Wrong.Unreadable
  | None => Err Sql.Wrong.IsNull

--| Held as its name: `low`, `medium` or `high`.
instance Severity.stored: Sql.Stored Severity := {
  kind = TextKind,
  nullable = False,
  write = severity => Sql.Value.Words severity.name,
  read = Severity.read,
  unheld = _ => None,
  back = cases
}

--| The order the program means, and not that of the texts in the column.
instance Severity.ranked: Sql.Ranked Severity := {
  rank = match
    | Low => (0, [0])
    | Medium => (0, [1])
    | High => (0, [2])
}

@[sql]
type Alarm = { id: Nat, severity: Severity }

type Site = { alarms: List Alarm }

def alarms: Sql.Table Site Alarm := Sql.table .alarms (key := .id)

def site: Site := { alarms = [{ id = 1, severity = High }, { id = 2, severity = Low }] }

--| Sent: `where "severity" >= $1` with `medium`.
def urgent: Sql.Query Site Alarm := alarms.all.where .severity (Sql.atLeast Medium)

--| PostgreSQL answers no row: `high` is before `medium`.
theorem urgentFindsHigh: (urgent.run site).map .id = [1] := byComputing

--| PostgreSQL answers 1, 2: `high`, then `low`.
theorem lowestFirst: ((alarms.all.orderBy .severity).run site).map .id = [2, 1] := byComputing

--| Prints what is sent.
def main (): {IO} () :=
  IO.print "${urgent.statement}"
  IO.print "${(alarms.all.orderBy .severity).statement}"
