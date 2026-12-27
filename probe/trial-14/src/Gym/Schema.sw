-- Written by `Sql.Migrate` from 1 migration, 0001_gym.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   bookings.standing: a type with a `Spelling` of "held", "paid", "released", "refunding" or "refunded"
--   people.role: a type with a `Spelling` of "member" or "staff"
namespace Gym.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, InstantKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "bookings",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "class", kind = IntegerKind, nullable = False },
        { name = "member", kind = IntegerKind, nullable = False },
        { name = "held", kind = InstantKind, nullable = False },
        { name = "cents", kind = IntegerKind, nullable = False },
        { name = "standing", kind = TextKind, nullable = False },
        { name = "payment", kind = TextKind, nullable = True },
        { name = "checkout", kind = TextKind, nullable = True },
        { name = "said", kind = TextKind, nullable = True }
      ],
      key = ["id"],
      unique = [],
      references = [
        { column = "class", target = "classes", key = "id" },
        { column = "member", target = "people", key = "id" }
      ],
      checks = ["CHECK ((standing = ANY (ARRAY['held'::text, 'paid'::text, 'released'::text, 'refunding'::text, 'refunded'::text])))"]
    },
    {
      name = "classes",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "starts", kind = InstantKind, nullable = False },
        { name = "places", kind = IntegerKind, nullable = False },
        { name = "cents", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    },
    {
      name = "people",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "role", kind = TextKind, nullable = False },
        { name = "hash", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["hash"]],
      references = [],
      checks = ["CHECK ((role = ANY (ARRAY['member'::text, 'staff'::text])))"]
    }
  ],
  migrations = [
    { number = 1, file = "0001_gym.sql", hash = "4db0cfb4871b4e6494871e15843ccd93171216d6be8d49d0c81631feabc0f822" }
  ]
}
