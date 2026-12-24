-- Written by `Sql.Migrate` from 1 migrations, the last 0001_tables.sql.
-- Don't edit it: add a migration and write it again.
namespace Village

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "books",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "title", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    },
    {
      name = "loans",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "book", kind = IntegerKind, nullable = False },
        { name = "reader", kind = IntegerKind, nullable = False },
        { name = "lent", kind = IntegerKind, nullable = False },
        { name = "due", kind = IntegerKind, nullable = False },
        { name = "returned", kind = IntegerKind, nullable = True }
      ],
      key = ["id"],
      unique = [],
      references = [
        { column = "book", target = "books", key = "id" },
        { column = "reader", target = "readers", key = "id" }
      ],
      checks = []
    },
    {
      name = "readers",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False },
        { name = "name", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    }
  ],
  migrations = [
    { number = 1, file = "0001_tables.sql", hash = "41ab34ef14feb419156d1596a3971a996860d24574f899bb36d5ccc05a66c7e3" }
  ]
}
