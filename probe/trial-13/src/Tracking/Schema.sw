-- Written by `Sql.Migrate` from 1 migration, 0001_parcels.sql.
-- Don't edit it: add a migration and write it again.
namespace Tracking.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, InstantKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "notes",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "parcel", kind = IntegerKind, nullable = False },
        { name = "body", kind = TextKind, nullable = False },
        { name = "written", kind = InstantKind, nullable = False }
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
        { name = "number", kind = TextKind, nullable = False },
        { name = "shipment", kind = TextKind, nullable = False },
        { name = "reference", kind = TextKind, nullable = True },
        { name = "status", kind = TextKind, nullable = False },
        { name = "message", kind = TextKind, nullable = False },
        { name = "updated", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    },
    {
      name = "syncs",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "started", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    }
  ],
  migrations = [
    { number = 1, file = "0001_parcels.sql", hash = "b53d5a4fffe7f763b1de3dfd5b10017c628c2750076416cff4d7936a5ae46e86" }
  ]
}
