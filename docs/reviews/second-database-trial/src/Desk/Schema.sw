-- Written by `Sql.Migrate` from 2 migrations, the last 0002_floors.sql.
-- Don't edit it: add a migration and write it again.
namespace Desk.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, InstantKind)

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
        { name = "note", kind = TextKind, nullable = True },
        { name = "made", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [
        { column = "person", target = "people", key = "id" },
        { column = "room", target = "rooms", key = "id" }
      ],
      checks = ["CHECK ((starts < ends))"]
    },
    {
      name = "people",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "email", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["email"]],
      references = [],
      checks = []
    },
    {
      name = "rooms",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "seats", kind = IntegerKind, nullable = False },
        { name = "floor", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["name"]],
      references = [],
      checks = []
    }
  ],
  migrations = [
    { number = 1, file = "0001_rooms.sql", hash = "5209528dfd21586861f3d868769a70b186deadb247a7680443ea35b210809ad3" },
    { number = 2, file = "0002_floors.sql", hash = "f237412a4ad23f44fbffe57507c63391313831751a1b7db33dc3345087a6a593" }
  ]
}
