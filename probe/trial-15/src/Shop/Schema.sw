-- Written by `Sql.Migrate` from 1 migration, 0001_shop.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   hires.standing: a type with a `Spelling` of "open" or "returned"
--   hires: |> .withCheck "ends_not_before_start" (row => row.starts ≤ row.ends)
--   reminders.standing: a type with a `Spelling` of "waiting", "accepted", "refused" or "unsure"
namespace Shop.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, InstantKind, DateKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "bikes",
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
      name = "hires",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "bike", kind = IntegerKind, nullable = False },
        { name = "customer", kind = TextKind, nullable = False },
        { name = "phone", kind = TextKind, nullable = False },
        { name = "starts", kind = DateKind, nullable = False },
        { name = "ends", kind = DateKind, nullable = False },
        { name = "standing", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "bike", target = "bikes", key = "id" }],
      checks = ["CHECK ((standing = ANY (ARRAY['open'::text, 'returned'::text])))", "CHECK ((starts <= ends))"]
    },
    {
      name = "reminders",
      columns = [
        { name = "hire", kind = IntegerKind, nullable = False },
        { name = "phone", kind = TextKind, nullable = False },
        { name = "message", kind = TextKind, nullable = False },
        { name = "until", kind = DateKind, nullable = False },
        { name = "tried", kind = InstantKind, nullable = True },
        { name = "standing", kind = TextKind, nullable = False }
      ],
      key = ["hire"],
      unique = [],
      references = [{ column = "hire", target = "hires", key = "id" }],
      checks = ["CHECK ((standing = ANY (ARRAY['waiting'::text, 'accepted'::text, 'refused'::text, 'unsure'::text])))"]
    },
    {
      name = "staff",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "tokenHash", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["tokenHash"]],
      references = [],
      checks = []
    }
  ],
  migrations = [
    { number = 1, file = "0001_shop.sql", hash = "fb7f5693b11f13bf4a1950dbaf99d5e730e8b0e689a7a46ca4fb8ff5df4c247c" }
  ]
}
