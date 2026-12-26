-- Written by `Sql.Migrate` from 7 migrations, the last 0007_to_pay.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   credits: |> .withCheck "credit_is_something" (row => row.amount > 0)
--   customers: |> .withCheck "term_is_short" (row => row.termDays ≤ 365)
--   invoices.state: a type with a `Spelling` of "draft", "sent", "disputed", "paid" or "void"
--   lines.rate: a type with a `Spelling` of "standard", "reduced" or "zero"
--   payments: |> .withCheck "amount_is_something" (row => row.amount > 0)
--   staff.role: a type with a `Spelling` of "admin", "editor" or "reader"
namespace Billing.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind, DateKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "credits",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "invoice", kind = IntegerKind, nullable = False },
        { name = "amount", kind = IntegerKind, nullable = False },
        { name = "reason", kind = TextKind, nullable = False },
        { name = "day", kind = DateKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "invoice", target = "invoices", key = "id" }],
      checks = ["CHECK ((amount > 0))"]
    },
    {
      name = "customers",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "email", kind = TextKind, nullable = False },
        { name = "country", kind = TextKind, nullable = False },
        { name = "termDays", kind = IntegerKind, nullable = False },
        { name = "legalName", kind = TextKind, nullable = False },
        { name = "tradingName", kind = TextKind, nullable = True }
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
        { name = "number", kind = IntegerKind, nullable = True },
        { name = "toPay", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["year", "number"]],
      references = [{ column = "customer", target = "customers", key = "id" }],
      checks = ["CHECK ((state = ANY (ARRAY['draft'::text, 'sent'::text, 'disputed'::text, 'paid'::text, 'void'::text])))"]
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
    },
    {
      number = 2,
      file = "0002_credits.sql",
      hash = "651692bfb48c1ac536922afac10816f4b80212ebb0ce05a35199fc41f70f8965"
    },
    {
      number = 3,
      file = "0003_disputed.sql",
      hash = "86f01e3169726a706a7cc54e04e9bcba1865274bdc8a8418bb5d229c1a9ea641"
    },
    { number = 4, file = "0004_names.sql", hash = "5f13b33a07c4dca8279517f7408c6749ebc36964c9e4430d7e2e9f979f59e2ce" },
    {
      number = 5,
      file = "0005_legal_name.sql",
      hash = "a91181d9c63a6a02042a6a4d05240b640230e74e9c5dbbe4b96d538b90e9a497"
    },
    {
      number = 6,
      file = "0006_name_default.sql",
      hash = "c953146f974202bab39e7a9dc6559e8846681b184794bb33298f80db8b313b8e"
    },
    { number = 7, file = "0007_to_pay.sql", hash = "ec8ae63f7acf0f962eb1653f19ae0baab766abd48afcb77ee1820f2e1df841b4" }
  ]
}
