-- expect-error: E-AUTO-FALSE
--| A link from a number to a text: no database makes such a reference,
--| and the error names the two columns and what each holds.
namespace SqlLinkKinds

import Std (List, Nat, Sql, Text)

type Job = { id: Nat, bike: Text }
type Charge = { job: Nat, pence: Nat }
type Shop = { jobs: List Job, charges: List Charge }

def Shop.chargeOf: Sql.Link Shop Charge Job := Sql.link "charges" (.charges) (.job) "jobs" (.jobs) (.bike)
