-- Written by `Sql.Migrate` from 2 migrations, the last 0002_cleaning.sql.
-- Don't edit it: add a migration and write it again.
namespace Meeting.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind, InstantKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "bookings",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "room", kind = IntegerKind, nullable = False },
        { name = "person", kind = IntegerKind, nullable = False },
        { name = "starts", kind = InstantKind, nullable = False },
        { name = "ends", kind = InstantKind, nullable = False },
        { name = "people", kind = IntegerKind, nullable = False },
        { name = "cleaned", kind = BooleanKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "room", target = "rooms", key = "id" }],
      checks = ["CHECK (((ends >= (starts + '00:15:00'::interval)) AND (ends <= (starts + '08:00:00'::interval))))"]
    },
    {
      name = "rooms",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "seats", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["name"]],
      references = [],
      checks = []
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_bookings.sql",
      hash = "0c383f553d34ec03f1a5d823ddc51c2454365b04e634df517121ad4ae37e0726"
    },
    {
      number = 2,
      file = "0002_cleaning.sql",
      hash = "cd949c1ad45865b5933b464c756a8d52ad124904f8adda7680c9cfc06c33646f"
    }
  ]
}
