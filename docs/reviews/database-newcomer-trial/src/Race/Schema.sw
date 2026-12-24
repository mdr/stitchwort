-- Written by `Sql.Migrate` from 2 migrations, the last 0002_category.sql.
-- Don't edit it: add a migration and write it again.
--
-- In the database and not said below:
--   finishes.crossed is timestamp with time zone, a type the library has no kind for: the column is left out
namespace Race.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "clubs",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["name"]],
      references = [],
      checks = []
    },
    {
      name = "finishes",
      columns = [
        { name = "runner", kind = IntegerKind, nullable = False },
        { name = "seconds", kind = IntegerKind, nullable = False }
      ],
      key = ["runner"],
      unique = [],
      references = [{ column = "runner", target = "runners", key = "id" }],
      checks = []
    },
    {
      name = "runners",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "bib", kind = IntegerKind, nullable = False },
        { name = "name", kind = TextKind, nullable = False },
        { name = "club", kind = IntegerKind, nullable = True },
        { name = "withdrawn", kind = BooleanKind, nullable = False },
        { name = "category", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["bib"]],
      references = [{ column = "club", target = "clubs", key = "id" }],
      checks = []
    }
  ],
  migrations = [
    { number = 1, file = "0001_race.sql", hash = "6ec1e78e639be2befa08140afed19ac34fe0ada6be95dc5deb68e1b2cf11f7c5" },
    {
      number = 2,
      file = "0002_category.sql",
      hash = "01daf22b0fbf5e8137ee091e701a7fbb7907f65fb056b1aa4f407a764d81c3b2"
    }
  ]
}
