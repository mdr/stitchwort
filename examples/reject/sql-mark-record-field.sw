-- expect-error: E-MARK-FIELD
--| A record isn't one column: its fields go in the row's own record, or the
--| columns are written by hand.
namespace SqlMarkRecordField

import Std (Nat, Sql)

type Weight = { grams: Nat }

@[sql]
type Parcel = { id: Nat, weight: Weight }
