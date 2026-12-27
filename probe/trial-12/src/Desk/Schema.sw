-- Written by `Sql.Migrate` from 1 migration, 0001_desk.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   asks.standing: a type with a `Spelling` of "waiting", "accepted" or "refused"
namespace Desk.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, InstantKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "asks",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "request", kind = TextKind, nullable = False },
        { name = "payment", kind = TextKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False },
        { name = "placed", kind = InstantKind, nullable = False },
        { name = "standing", kind = TextKind, nullable = False },
        { name = "refund", kind = TextKind, nullable = True }
      ],
      key = ["id"],
      unique = [["request"]],
      references = [],
      checks = ["CHECK ((standing = ANY (ARRAY['waiting'::text, 'accepted'::text, 'refused'::text])))"]
    },
    {
      name = "refunds",
      columns = [
        { name = "id", kind = TextKind, nullable = False },
        { name = "payment", kind = TextKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False },
        { name = "customer", kind = TextKind, nullable = True },
        { name = "status", kind = TextKind, nullable = False },
        { name = "reference", kind = TextKind, nullable = True },
        { name = "created", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    }
  ],
  migrations = [
    { number = 1, file = "0001_desk.sql", hash = "b7feff353355c010e6034ab22cf234102f83ee658c73d8d22b7ab188bbcec52f" }
  ]
}
