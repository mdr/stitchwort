-- Written by `Sql.Migrate` from 1 migration, 0001_invoices.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   customers: |> .withCheck "term_is_short" (row => row.termDays ≤ 365)
--   invoices.state: a type with a `Spelling` of "draft", "sent", "paid" or "void"
--   lines.rate: a type with a `Spelling` of "standard", "reduced" or "zero"
--   payments: |> .withCheck "amount_is_something" (row => row.amount > 0)
--   staff.role: a type with a `Spelling` of "admin", "editor" or "reader"
namespace Billing.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind, DateKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "customers",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "email", kind = TextKind, nullable = False },
        { name = "country", kind = TextKind, nullable = False },
        { name = "termDays", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["email"]],
      references = [],
      checks = ["CHECK ((\"termDays\" <= 365))"]
    },
    {
      name = "invoices",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "customer", kind = IntegerKind, nullable = False },
        { name = "state", kind = TextKind, nullable = False },
        { name = "day", kind = DateKind, nullable = False },
        { name = "due", kind = DateKind, nullable = True },
        { name = "note", kind = TextKind, nullable = True },
        { name = "reference", kind = TextKind, nullable = True },
        { name = "total", kind = IntegerKind, nullable = False },
        { name = "overdue", kind = BooleanKind, nullable = False },
        { name = "year", kind = IntegerKind, nullable = True },
        { name = "number", kind = IntegerKind, nullable = True }
      ],
      key = ["id"],
      unique = [["year", "number"]],
      references = [{ column = "customer", target = "customers", key = "id" }],
      checks = ["CHECK ((state = ANY (ARRAY['draft'::text, 'sent'::text, 'paid'::text, 'void'::text])))"]
    },
    {
      name = "lines",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "invoice", kind = IntegerKind, nullable = False },
        { name = "position", kind = IntegerKind, nullable = False },
        { name = "description", kind = TextKind, nullable = False },
        { name = "thousandths", kind = IntegerKind, nullable = False },
        { name = "price", kind = IntegerKind, nullable = False },
        { name = "rate", kind = TextKind, nullable = False },
        { name = "net", kind = IntegerKind, nullable = False },
        { name = "vat", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["invoice", "position"]],
      references = [{ column = "invoice", target = "invoices", key = "id" }],
      checks = ["CHECK ((rate = ANY (ARRAY['standard'::text, 'reduced'::text, 'zero'::text])))"]
    },
    {
      name = "payments",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "invoice", kind = IntegerKind, nullable = False },
        { name = "reference", kind = TextKind, nullable = False },
        { name = "amount", kind = IntegerKind, nullable = False },
        { name = "day", kind = DateKind, nullable = False }
      ],
      key = ["id"],
      unique = [["reference"]],
      references = [{ column = "invoice", target = "invoices", key = "id" }],
      checks = ["CHECK ((amount > 0))"]
    },
    {
      name = "staff",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "role", kind = TextKind, nullable = False },
        { name = "tokenHash", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["tokenHash"]],
      references = [],
      checks = ["CHECK ((role = ANY (ARRAY['admin'::text, 'editor'::text, 'reader'::text])))"]
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_invoices.sql",
      hash = "c2af1383046f378dbd2462614681d43bb9dd85ee1cf2555cbc36853d939ba957"
    }
  ]
}
