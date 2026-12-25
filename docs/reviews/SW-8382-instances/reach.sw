-- What the audit's walk sees of an instance. The mark can't be put on an
-- interface today, so a record that is marked (`Sql.Order`) stands in each
-- instance here: where the instance is found, the record in it is.
import Std (IO, List, Nat, Option, Sql, Text)

@[sql]
type Job = { id: Nat }

type Shop = { jobs: List Job }

interface Vouched (a: Type) = { order: Sql.Order a, by: Text }

def use [auto vouched: Vouched a]: Text := vouched.order.text

type A = new Nat

instance A.vouched: Vouched A := { order = { said = _ => "\"id\"", rank = _ => (0, []) }, by = "a" }

theorem bySearch: use [a := A] = "\"id\"" := byComputing

def made (a: Type) (by: Text): Vouched a := { order = { said = _ => "\"id\"", rank = _ => (0, []) }, by }

type B = new Nat

instance B.vouched: Vouched B := made B "b"

theorem byFunction: use [a := B] = "\"id\"" := byComputing

instance vouchedOption [auto of: Vouched a]: Vouched (Option a) :=
  { order = { said = of.order.said, rank = _ => (0, []) }, by = of.by }

theorem throughOption: use [a := Option A] = "\"id\"" := byComputing

theorem byName: use [vouched := made Job "job"] = "\"id\"" := byComputing

theorem inStatement: use [vouched := ({ order = { said = _ => "\"id\"", rank = _ => (0, []) }, by = "" }: Vouched Job)]
      = "\"id\"" :=
  byComputing

--| Made by the library's functions alone.
instance Job.vouched: Vouched Job := { order = (Sql.the .id).ascending, by = "job" }

theorem honest: use [a := Job] = "\"id\"" := byComputing

theorem aboutAll ∀ (a: Type) [auto vouched: Vouched a]: use [a := a] = vouched.order.text := byComputing
