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
  ],
  migrations = [
    {
      number = 1,
      file = "0001_parcels.sql",
      hash = "2a0e4fc514a7355343daaab507d182f299f3d9ab9c9f650839ffd95ebdae4fad"
    },
    { number = 2, file = "0002_sender.sql", hash = "a7586020e53f804f7868f6f116f23b33348f74eb75641a9822d3f71339b10d59" }
  ]
}
