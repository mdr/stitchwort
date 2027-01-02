-- Written by `Sql.Migrate` from 2 migrations, the last 0002_staff.sql.
-- Don't edit it: add a migration and write it again.
namespace Lending.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind, DateKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "books",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "isbn", kind = TextKind, nullable = False },
        { name = "title", kind = TextKind, nullable = False },
        { name = "authors", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["isbn"]],
      references = [],
      checks = []
    },
    {
      name = "copies",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "book", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "book", target = "books", key = "id" }],
      checks = []
    },
    {
      name = "loans",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "request", kind = TextKind, nullable = False },
        { name = "copy", kind = IntegerKind, nullable = False },
        { name = "member", kind = IntegerKind, nullable = False },
        { name = "due", kind = DateKind, nullable = False },
        { name = "renewals", kind = IntegerKind, nullable = False },
        { name = "returned", kind = DateKind, nullable = True }
      ],
      key = ["id"],
      unique = [["request"]],
      references = [
        { column = "copy", target = "copies", key = "id" },
        { column = "member", target = "members", key = "id" }
      ],
      checks = []
    },
    {
      name = "members",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "staff", kind = BooleanKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    },
    {
      name = "reservations",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "book", kind = IntegerKind, nullable = False },
        { name = "member", kind = IntegerKind, nullable = False },
        { name = "copy", kind = IntegerKind, nullable = True }
      ],
      key = ["id"],
      unique = [["book", "member"]],
      references = [
        { column = "book", target = "books", key = "id" },
        { column = "copy", target = "copies", key = "id" },
        { column = "member", target = "members", key = "id" }
      ],
      checks = []
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_lending.sql",
      hash = "4bdf19182e01fdca8e737f0bdb79744c1f8a738af98a1575b4377c4b3ce62b5f"
    },
    { number = 2, file = "0002_staff.sql", hash = "7f3625df2b1547250c6b6ed96bb7eeb0c4573e10debd056f3dbe3a4bab112efd" }
  ]
}
