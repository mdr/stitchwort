-- Written by `Sql.Migrate` from 2 migrations, the last 0002_contacts.sql.
-- Don't edit it: add a migration and write it again.
namespace Book.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, InstantKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "addresses",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "contact", kind = IntegerKind, nullable = False },
        { name = "label", kind = TextKind, nullable = False },
        { name = "street", kind = TextKind, nullable = False },
        { name = "city", kind = TextKind, nullable = False },
        { name = "postcode", kind = TextKind, nullable = True },
        { name = "country", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "contact", target = "contacts", key = "id" }],
      checks = []
    },
    {
      name = "contacts",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "team", kind = IntegerKind, nullable = False },
        { name = "name", kind = TextKind, nullable = False },
        { name = "folded", kind = TextKind, nullable = False },
        { name = "email", kind = TextKind, nullable = True },
        { name = "phone", kind = TextKind, nullable = True },
        { name = "note", kind = TextKind, nullable = False },
        { name = "made", kind = InstantKind, nullable = False },
        { name = "changed", kind = InstantKind, nullable = False },
        { name = "version", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["team", "email"]],
      references = [{ column = "team", target = "teams", key = "id" }],
      checks = []
    },
    {
      name = "members",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "team", kind = IntegerKind, nullable = False },
        { name = "person", kind = IntegerKind, nullable = False },
        { name = "role", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["team", "person"]],
      references = [
        { column = "person", target = "people", key = "id" },
        { column = "team", target = "teams", key = "id" }
      ],
      checks = ["CHECK ((role = ANY (ARRAY['owner'::text, 'editor'::text, 'reader'::text])))"]
    },
    {
      name = "people",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "token", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["token"]],
      references = [],
      checks = []
    },
    {
      name = "teams",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_people_and_teams.sql",
      hash = "c511823a0ffb4f55e7b1ea5893b436cb3bf4bff53f58a3d6ea937114f69250bc"
    },
    {
      number = 2,
      file = "0002_contacts.sql",
      hash = "b1acb1b797b49745b490b98d46c896575024d06d9ef1a56dbe2b034bba1e78c7"
    }
  ]
}
