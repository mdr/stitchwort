-- Written by `Sql.Migrate` from 4 migrations, the last 0004_shortages.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   shortages.standing: a type with a `Spelling` of "waiting", "told", "refused" or "unsure"
--   stock: |> .withCheck "pieces_not_negative" (row => row.pieces ≥ 0)
namespace Warehouse.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind, InstantKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "dispatches",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "order", kind = TextKind, nullable = False },
        { name = "product", kind = IntegerKind, nullable = False },
        { name = "pieces", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "product", target = "products", key = "id" }],
      checks = []
    },
    {
      name = "products",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "least", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["name"]],
      references = [],
      checks = []
    },
    {
      name = "receipts",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "product", kind = IntegerKind, nullable = False },
        { name = "pieces", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "product", target = "products", key = "id" }],
      checks = []
    },
    {
      name = "reservations",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "order", kind = TextKind, nullable = False },
        { name = "shelf", kind = IntegerKind, nullable = False },
        { name = "product", kind = IntegerKind, nullable = False },
        { name = "pieces", kind = IntegerKind, nullable = False },
        { name = "made", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [["order", "shelf", "product"]],
      references = [
        { column = "product", target = "products", key = "id" },
        { column = "shelf", target = "shelves", key = "id" }
      ],
      checks = []
    },
    {
      name = "shelves",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "most", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["name"]],
      references = [],
      checks = []
    },
    {
      name = "shortages",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "product", kind = IntegerKind, nullable = False },
        { name = "pieces", kind = IntegerKind, nullable = False },
        { name = "since", kind = InstantKind, nullable = False },
        { name = "standing", kind = TextKind, nullable = False },
        { name = "over", kind = BooleanKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "product", target = "products", key = "id" }],
      checks = ["CHECK ((standing = ANY (ARRAY['waiting'::text, 'told'::text, 'refused'::text, 'unsure'::text])))"]
    },
    {
      name = "stock",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "shelf", kind = IntegerKind, nullable = False },
        { name = "product", kind = IntegerKind, nullable = False },
        { name = "pieces", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["shelf", "product"]],
      references = [
        { column = "product", target = "products", key = "id" },
        { column = "shelf", target = "shelves", key = "id" }
      ],
      checks = ["CHECK ((pieces >= 0))"]
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_warehouse.sql",
      hash = "3203dfbfdc6feefedee653f869cb9febc7368a5427a8f0f057f74e2e891f5c01"
    },
    { number = 2, file = "0002_limits.sql", hash = "c3c3205e11a5dcf403332f2f272730bf083d060fa0436dbecb5d879370bd24a4" },
    {
      number = 3,
      file = "0003_reservations.sql",
      hash = "109718bff5eef41de1cf6298cba2498eeb940ee19303084292f4cf490caf658e"
    },
    {
      number = 4,
      file = "0004_shortages.sql",
      hash = "75308f1507fde72683546cc8dfca07af27c2b2d264213c93cd8ff5e941db6ecf"
    }
  ]
}
