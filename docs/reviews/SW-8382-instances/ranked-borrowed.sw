-- Two honest instances that are false together: the column holds the number
-- negated, and the order is borrowed from the number itself.
import Std (Int, IO, List, Nat, Sql, Text)

type Depth = new Int

--| Held as a height: 30 below is -30.
instance Depth.stored: Sql.Stored Depth :=
  Sql.Stored.through (depth => 0 - depth.value) (height => Depth (0 - height)) (depth => arithmetic)

--| Deeper is more.
instance Depth.ranked: Sql.Ranked Depth := { rank = depth => (0, [depth.value]) }

@[sql]
type Dive = { id: Nat, depth: Depth }

type Log = { dives: List Dive }

def dives: Sql.Table Log Dive := Sql.table .dives (key := .id)

def log: Log := { dives = [{ id = 1, depth = Depth 30 }, { id = 2, depth = Depth 5 }] }

--| Sent: `where "depth" >= $1` with -10.
def deep: Sql.Query Log Dive := dives.all.where .depth (Sql.atLeast (Depth 10))

--| PostgreSQL answers dive 2: -5 is at least -10, and -30 is not.
theorem deepFindsTheDeep: (deep.run log).map .id = [1] := byComputing

--| Prints what is sent.
def main (): {IO} () := IO.print "${deep.statement}"
