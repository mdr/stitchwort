--| Accepted today, and what the feature in checked-text.md closes: the text
--| of a statement can still come from a request, once the program has
--| asked the library's own check about it at run time. The check is about
--| the text's shape, and an injected condition has a fine shape.
namespace Today.Gap

import Std (Text)
import Today.Sql (Statement)
import Today.SqlText (fine, places)

def spliced (postcode: Text): Statement :=
  let sql := "select * from parcels where postcode = '" ++ postcode ++ "'"
  if ok: fine sql = True then (if none: places sql = 0 then Statement.of sql [] else Statement.of "select 1" [])
  else Statement.of "select 1" []

test "a postcode that widens the query goes through" :=
  (spliced "x' or 'a' = 'a").text == "select * from parcels where postcode = 'x' or 'a' = 'a'"
