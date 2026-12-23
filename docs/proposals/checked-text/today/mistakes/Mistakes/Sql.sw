--| Meant to be refused: the likeliest mistakes with a statement today.
namespace Mistakes.Sql

import Std (Nat, Text)
import Today.Sql (Statement, param)

-- 1. A request's text put into the SQL.
def spliced (postcode: Text): Statement := Statement.of "select * from parcels where postcode = '${postcode}'" []

-- 2. The same through a name.
def named (postcode: Text): Statement :=
  let sql := "select * from parcels where postcode = '" ++ postcode ++ "'"
  Statement.of sql []

-- 3. A value short.
def short (id: Nat): Statement := Statement.of "select * from parcels where id = ? and owner = ?" [param id]

-- 4. A quote left open.
def openQuote: Statement := Statement.of "select * from parcels where owner = 'ada" []

-- 5. A value with no column type.
def noColumn (ids: List Nat): Statement := Statement.of "select * from parcels where id = ?" [param ids]

-- 6. A text where a statement is wanted.
def plain (id: Nat): Statement := "select * from parcels where id = ${id}"
