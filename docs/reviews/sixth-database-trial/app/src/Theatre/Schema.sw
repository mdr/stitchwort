-- Written by `Sql.Migrate` from 1 migration, 0001_theatre.sql.
-- Don't edit it: add a migration and write it again.
namespace Theatre.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, InstantKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "orders",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "show", kind = IntegerKind, nullable = False },
        { name = "customer", kind = TextKind, nullable = False },
        { name = "made", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "show", target = "shows", key = "id" }],
      checks = []
    },
    {
      name = "seats",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "show", kind = IntegerKind, nullable = False },
        { name = "row", kind = TextKind, nullable = False },
        { name = "number", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["show", "row", "number"]],
      references = [{ column = "show", target = "shows", key = "id" }],
      checks = []
    },
    {
      name = "shows",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "title", kind = TextKind, nullable = False },
        { name = "starts", kind = InstantKind, nullable = False },
        { name = "most", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = ["CHECK ((most > 0))"]
    },
    {
      name = "tickets",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "order", kind = IntegerKind, nullable = False },
        { name = "seat", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["seat"]],
      references = [
        { column = "order", target = "orders", key = "id" },
        { column = "seat", target = "seats", key = "id" }
      ],
      checks = []
    }
  ],
  migrations = [
    { number = 1, file = "0001_theatre.sql", hash = "0b8869cf6ffc63eec88b54273b04488ed84b1cb2b3c97ee0bc944c8e0d383961" }
  ]
}
