-- Written by `Sql.Migrate` from 2 migrations, the last 0002_reference.sql.
-- Don't edit it: add a migration and write it again.
--
-- Checks of the database that the program can have too, on its tables:
--   bookings.state: a type with a `Spelling` of "booked" or "cancelled"
--   deposits.state: a type with a `Spelling` of "owed", "asked", "paid", "failed", "refund_owed", "refunded" or "void"
--   staff.role: a type with a `Spelling` of "desk" or "reader"
namespace Workshop.Schema

import Std (Bool, Sql)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind, InstantKind, DateKind)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "bookings",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "customer", kind = TextKind, nullable = False },
        { name = "bike", kind = TextKind, nullable = False },
        { name = "day", kind = DateKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False },
        { name = "state", kind = TextKind, nullable = False },
        { name = "reference", kind = TextKind, nullable = True }
      ],
      key = ["id"],
      unique = [["reference"]],
      references = [],
      checks = ["CHECK ((state = ANY (ARRAY['booked'::text, 'cancelled'::text])))"]
    },
    {
      name = "deposits",
      columns = [
        { name = "booking", kind = IntegerKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False },
        { name = "source", kind = TextKind, nullable = False },
        { name = "state", kind = TextKind, nullable = False },
        { name = "payment", kind = TextKind, nullable = True }
      ],
      key = ["booking"],
      unique = [],
      references = [{ column = "booking", target = "bookings", key = "id" }],
      checks = ["CHECK ((state = ANY (ARRAY['owed'::text, 'asked'::text, 'paid'::text, 'failed'::text, 'refund_owed'::text, 'refunded'::text, 'void'::text])))"]
    },
    {
      name = "events",
      columns = [
        { name = "id", kind = TextKind, nullable = False },
        { name = "received", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    },
    {
      name = "notices",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "booking", kind = IntegerKind, nullable = False },
        { name = "body", kind = TextKind, nullable = False },
        { name = "due", kind = InstantKind, nullable = False },
        { name = "sent", kind = BooleanKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "booking", target = "bookings", key = "id" }],
      checks = []
    },
    {
      name = "staff",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False },
        { name = "token_hash", kind = TextKind, nullable = False },
        { name = "role", kind = TextKind, nullable = False }
      ],
      key = ["id"],
      unique = [["token_hash"]],
      references = [],
      checks = ["CHECK ((role = ANY (ARRAY['desk'::text, 'reader'::text])))"]
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_bookings.sql",
      hash = "c61413a9a5289f9082833b5098f89f1089813078ed7462e003c4222732c594bc"
    },
    {
      number = 2,
      file = "0002_reference.sql",
      hash = "f7ca65adcfbf1a5f79c08e18102ad5dd783befac67689a254b297483684e7223"
    }
  ]
}
