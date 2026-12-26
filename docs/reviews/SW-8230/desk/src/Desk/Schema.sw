-- Written by `Sql.Migrate` from 1 migration, 0001_bookings.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   bookings: |> .withCheck "ends_after_start" (row => row.starts < row.ends)
namespace Desk

import Std (Bool, Sql)
import Std.Sql.Kind (IntegerKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "bookings",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "starts", kind = IntegerKind, nullable = False },
        { name = "ends", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = ["CHECK ((starts < ends))"]
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_bookings.sql",
      hash = "28a837cb30d182a191015de5fcfd3ec8faea0e04f7f4117adcfae25a00590d0c"
    }
  ]
}
