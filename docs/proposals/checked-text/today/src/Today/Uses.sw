--| The statements and dates of checked-text.md's "today" column, used from
--| outside their types' homes, where a program would use them.
namespace Today.Uses

import Std (Nat, Text)
import Today.Date (Date)
import Today.Sql (Statement, param)

def find (id: Nat) (owner: Text): Statement :=
  Statement.of "select owner, postcode from parcels where id = ? and owner = ?" [param id, param owner]

test "the text is fixed and the values travel beside it" :=
  (find 7 "'); drop table parcels; --").text == "select owner, postcode from parcels where id = $1 and owner = $2"

test "a date" := (Date.of "2026-12-23").show == "23.12.2026"

test "a leap day" := (Date.of "2028-02-29").show == "29.2.2028"
