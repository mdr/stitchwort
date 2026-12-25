-- The mend proposed: a value's place, amount and words worked out from what is
-- written, and not said by an instance. The theorems say that this is what the
-- library's own instances say, so nothing would change for them.
import Std (Bool, Date, Instant, Int, IO, List, Nat, Option, SafeInt, SafeNat, Sql, Text)
import Std.Sql.Value (Day, Flag, Moment, Null, Whole, Words)

def place: (value: Sql.Value) → (Nat, List Int)
  | Null => (1, [])
  | Whole number => (0, [number])
  | Flag flag => (0, [if flag then 1 else 0])
  | Moment instant => (0, [instant.sinceEpoch])
  | Day date => (0, [date.days])
  | Words text => (0, Sql.codePoints text)

def amount: (value: Sql.Value) → Option Int := match some | Whole number => number

def words: (value: Sql.Value) → Option Text := match some | Words text => text

def Placed (a: Type) [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a]: Prop :=
  ∀ (x: a) => ranked.rank x = place (stored.write x)

theorem placedNat: Placed Nat := x => byComputing

theorem placedInt: Placed Int := x => byComputing

theorem placedSafeNat: Placed SafeNat := x => byComputing

theorem placedSafeInt: Placed SafeInt := x => byComputing

theorem placedBool: Placed Bool := x => byComputing

theorem placedInstant: Placed Instant := x => byComputing

theorem placedDate: Placed Date := x => byComputing

theorem placedOption: Placed (Option Instant) := cases

theorem amountNat ∀ (n: Nat): (Sql.Numeric.nat).amount n = amount ((Sql.Stored.the: Sql.Stored Nat).write n) :=
  byComputing

theorem amountOption ∀ (n: Option Int):
    (Sql.Stored.the: Sql.Stored (Option Int)).write n
      |> amount
      |> (found => found = (Sql.Numeric.option: Sql.Numeric (Option Int)).amount n) :=
  cases n

theorem wordsText ∀ (text: Text): Sql.Worded.text.words text = words ((Sql.Stored.the: Sql.Stored Text).write text) :=
  byComputing

-- The dives of ranked-borrowed.sw, with the order worked out.
type Depth = new Int

instance Depth.stored: Sql.Stored Depth :=
  Sql.Stored.through (depth => 0 - depth.value) (height => Depth (0 - height)) (depth => arithmetic)

def ranked [auto stored: Sql.Stored a]: Sql.Ranked a := { rank = x => place (stored.write x) }

instance Depth.ranked: Sql.Ranked Depth := ranked

@[sql]
type Dive = { id: Nat, depth: Depth }

type Log = { dives: List Dive }

def dives: Sql.Table Log Dive := Sql.table .dives (key := .id)

def log: Log := { dives = [{ id = 1, depth = Depth 30 }, { id = 2, depth = Depth 5 }] }

--| As PostgreSQL answers, and so the false theorem can't be proved.
theorem deepFindsTheShallow: ((dives.all.where .depth (Sql.atLeast (Depth 10))).run log).map .id = [2] := byComputing
