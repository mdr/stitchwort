-- Written by `Sql.Migrate` from 2 migrations, the last 0002_sender.sql.
-- Don't edit it: add a migration and write it again.
namespace Post

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "couriers",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "name", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    },
    {
      name = "events",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "parcel", kind = IntegerKind, nullable = False },
        { name = "kind", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "parcel", target = "parcels", key = "id" }],
      checks = []
    },
    {
      name = "parcels",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "tracking", kind = TextKind, nullable = False },
        { name = "sender", kind = TextKind, nullable = False },
        { name = "grams", kind = IntegerKind, nullable = False },
        { name = "courier", kind = IntegerKind, nullable = True },
        { name = "delivered", kind = BooleanKind, nullable = False }
      ],
      key = ["id"],
      unique = [["tracking"]],
      references = [{ column = "courier", target = "couriers", key = "id" }],
      checks = ["CHECK ((grams > 0))"]
    }
  ]
}
