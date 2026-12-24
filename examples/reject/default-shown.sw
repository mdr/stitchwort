-- expect-error: E-AUTO-FALSE
--| A default that an error mentions is shown as its value, and where that
--| isn't known, as the default is declared with the call's arguments in it:
--| never by the name of the definition that holds it.
namespace DefaultShown

import Std (FieldOf, List, Nat, Sql, Text)

type Job = { id: Nat, bike: Text }
type Shop = { jobs: List Job }

def twice (n: Nat): Nat := n + n

def within (n: Nat) (top: Nat := twice n) (low: Nat := top + 1) [auto fits: low ≤ n]: Nat := n

def named (rows: FieldOf Shop (List from)) (name: Text := Sql.tableName rows) [auto fits: name = "bikes"]: Nat := 1

-- `7`'s defaults are 14 and 15.
def ofNumber: Nat := within 7

-- Nothing says what `twice n` is.
def ofVariable (n: Nat): Nat := within n

-- `named` can't be called, though its argument is one the default needs too.
def ofField: Nat := named .jobs

type Range = { from: Nat, until: Nat := twice from }

def short (range: Range) [auto fits: range.until ≤ 3]: Nat := range.from

-- A field's default is shown the same way: `until` is `twice n`.
def ofRecord (n: Nat): Nat := short { from = n }
