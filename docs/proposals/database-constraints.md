# PostgreSQL's own constraints in the model (SW-8230)

Status: a paper for Matt's decisions, nothing here is built. The questions are at the end.

**The problem.** A table in PostgreSQL can carry rules the library doesn't know: a check (`check (starts < ends)`) or an exclusion constraint (`exclude using gist (int8range(starts, ends) with &&)`, "no two bookings overlap"). The model saves a row that the database would refuse. So the tests say 200, the theorems speak of a saved row, and a real caller gets a 500.

**What happens today** (built in SW-8230, not part of the question):

- Beside a check the service starts, with one line that lists the checks. A write that breaks one is a 500, and nothing of its transaction is saved.
- Beside an exclusion constraint the service refuses to start, until the author accepts the constraint by name.
- An insert that such a rule refuses is never answered `Taken`.
- There is already one way to a proved 409: keep the rule in the program. A transaction reads the bookings in the way before it adds one, and a theorem stated with `Sql.keeps` shows that no two ever overlap. The constraint may stay in the database, accepted by name.

**The change** would let the author say in the table's declaration what the database refuses, so that the model refuses it too. There are two ways.

## The service today

```stitchwort
type Room = { bookings: List Booking }

def Bookings.table: Sql.Table Room Booking :=
  Sql.table "bookings"
    (.bookings)
    (Sql.Shape.of (id starts ends => { id, starts, ends }) |> .with (.id) |> .with (.starts) |> .with (.ends))
    (key := (.id))

def answered (saved: Result () Sql.Clash): {Throw ApiError} Response := match saved with
  | Ok _ => Http.ok "saved"
  | Err clash => Http.refuse Status.conflict "clash" "${clash}"
```

This is checked: it is [the service](../reviews/SW-8230/desk/src/Desk/Main.sw) the scripts of SW-8230 run.

## A: `unmodelled`, the database's choice as data in the model

The model gets a field that says which constraints refuse which rows. The program never reads it. A test fills it in, and a theorem holds for every value of it.

```stitchwort
type Room = { bookings: List Booking, unmodelled: Sql.Unmodelled Booking }

-- in the table's declaration
    (unmodelled := (.unmodelled))
    (excludes := ["no_overlap"]) (checks := ["ends_after_start"])

-- the handler has two more answers
  | Err (Sql.Clash.Excluded _) => Http.refuse Status.conflict "overlaps" "the room is taken then"
  | Err (Sql.Clash.CheckFails _ _) => Http.refuse Status.unprocessable "bad_times" "a booking ends after it starts"

test "an overlapping booking is a 409" :=
  let room := (refused: List Text) =>
    ({ bookings = [late], unmodelled = { refuses = name rows => name ∈ refused } }: Room)
  status (insert over (room ["no_overlap"])) == 409 ∧ status (insert over (room [])) == 201
```

The declaration and the handler's lines are a sketch. The test is checked, in [two-ways.sw](database-constraints/two-ways.sw), over a small insert defined there.

The test shows the weakness. The same booking is a 409 or a 201 depending on what the test's author picks, and nothing connects the pick to overlapping. The test proves that the 409 arm exists, not when it is taken.

## B: the rule written beside the constraint

```stitchwort
def Bookings.table: Sql.Table Room Booking :=
  Sql.table "bookings"
    … as today …
    (rules := [
      Sql.checks "ends_after_start" (booking => booking.starts < booking.ends),
      Sql.excludes "no_overlap" (one other => one.starts < other.ends && other.starts < one.ends)
    ])

test "an overlapping booking is a 409, one that starts as the other ends is saved" :=
  status (insert over { bookings = [late] }) == 409
    ∧ status (insert { over | starts = 20 } { bookings = [late] }) == 201

theorem savedMeetsNone ∀ (new: Booking) (room after: Room) (saved: insert new room = Ok after):
    room.bookings.any (overlap new) = False
```

The handler's two new answers are as in A. The declaration is a sketch. The test and the theorem are checked in two-ways.sw, over a small insert defined there. The theorem can't be stated in A.

SW-8065 is shortening the declaration. In that form, with `@[sql]` on the record, the rules are most of what is left (a sketch too, since the short form isn't on main):

```stitchwort
@[sql]
type Booking = { id: Nat, starts: Nat, ends: Nat }

-- A
def Bookings.table: Sql.Table Room Booking :=
  Sql.table .bookings (unmodelled := .unmodelled) (excludes := ["no_overlap"]) (checks := ["ends_after_start"])

-- B
def Bookings.table: Sql.Table Room Booking :=
  Sql.table .bookings (rules := [
    Sql.checks "ends_after_start" (booking => booking.starts < booking.ends),
    Sql.excludes "no_overlap" (one other => one.starts < other.ends && other.starts < one.ends)
  ])
```

A is shorter here, but what it leaves out is what the constraints say, and a reader has to open the migration to find that. B grows by a line for each constraint, and each line is about bookings.

## The two compared

| | A: `unmodelled` | B: the rule in the declaration |
|---|---|---|
| A newcomer writes | a field in the model that is no table, two lists of names, a function in every test | one line a constraint, in the program's words |
| A newcomer reads | "`refuses = name rows => …`": what is this for? | "a booking starts before it ends" |
| Tests | the author picks each refusal | the rows decide |
| Laws | a saved row passed every constraint, whatever those are | a saved row satisfies the rule, and theorems may use it |
| Existing insert laws | need a new clause for a refusal | the same clause; a table with no rules keeps today's words |
| Trusted | nothing more: every choice is covered | that the rule means what the constraint means |
| Constraint and rule disagree | can't happen | see below |

B reads better by a wide margin, and that weighs heavily: the table declaration is already said to be hard to follow (SW-8065). A adds a concept that has no counterpart in the author's problem.

## What B trusts, and how little that can be

The two kinds of rule differ here.

**A check is about one row**, and an insert or a change has the whole row in hand. So the library can run the author's rule itself before it sends anything. Then the program's writes satisfy the rule whatever the database does, and nothing new is trusted for that. Two disagreements are left:

- The constraint is stricter than the rule. The model says saved, the database refuses: a failure that names the check, as today. It is loud.
- The rule is stricter than the constraint. A row written by another program may break the rule. That is already on the list of trusted things ("nobody else breaks the rule").

A `set`, which updates rows it hasn't read, must read them first, in its transaction. SQL's null needs care: a check that comes out as null passes, so a rule on an `Option` column has to say what it does with `None`.

**An exclusion is about all the other rows**, which the program doesn't have in hand. If the rule says two bookings meet and the constraint lets them pass, the theorem above is false and nobody is told. Three things narrow that, and none closes it:

1. `stitchwort audit` lists it, as it lists the meaning given to a SQL text today: "that `no_overlap` refuses what its rule says".
2. A test helper that sends pairs of rows to a real database and compares its answers with the rule's.
3. For simple expressions, reading the constraint from the schema file and comparing it with the rule. The library already reads a subset of SQL text, but ranges and `&&` are outside it.

The alternative that closes it is to ask the database for a row in the way, in the same transaction. But that is the read-then-write of today, already provable with `Sql.keeps` and with nothing trusted.

## One write, two answers

There is one limit that both ways share. Within one transaction the same insert could be answered differently: a rival's booking that this transaction can't see can still stand in its way. For an insert this is settled: with `on conflict do nothing`, a serializable transaction that meets a row it can't see gets a 40001, and the library runs it again and then sees the row.

For an *update* there is no such clause, and PostgreSQL answers 23P01 (or 23505 for a unique column). The library runs a transaction again on 40001 and 40P01 only. For unique columns it asks for the clash before it updates, and doesn't catch the error. So an update under either way should do the same: ask first where there is something to ask. Rerunning on 23P01 is *not* what the library does for a unique key today, and in B a rerun would be sound only for a constraint the program declares, with the same limit on tries. This needs a two-connection test before it is built.

## Recommendation

Build **B for checks**, with the rule run by the program before the write. It gives a 422 that tests reach by themselves, a fact that theorems can use, and no new trust. Leave exclusion constraints as they are now: refuse to start, or accept by name and keep the rule in a transaction, which is proved. Don't build A.

## Decisions for Matt

1. **Checks: A, B, or neither?** Recommended: B, the program running the rule itself.
2. **May a theorem rest on a rule that only the database enforces?** This is `Sql.excludes`. Recommended: no, not while a transaction that reads first gives the same answer with a proof. If yes, it goes on the audit's list and comes with the test helper.
3. **When?** Recommended: after SW-8065 has settled how a table declaration reads, since B adds a line to it.
