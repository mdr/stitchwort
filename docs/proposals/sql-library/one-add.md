# One type for a write that makes several numbers (SW-8024)

**Answer (the orchestrator's call, 24 Dec 2026): neither is built.** No
program here needs a chain, a transaction with two adds does the job
today, and a weaker `savedIs` is not acceptable. When a program does
need one, the variant to build is the second below ("the answer is
everything that was made").

The page asked for before anything is built: the programs that have such
writes, before and after, and what happens to the laws. The sketch is in
`docs/proposals/sql-library.md`, "The made column is the table's own".
The model beside this file, `one-add.sw`, checks.

## What there is today

`Sql.Add db` is one insert whose number the database makes, with writes
round it. Three things join:

| Written | Type | Means |
|---|---|---|
| `table.add make` | `Sql.Add db` | the insert; answers the number |
| `add.then (n => write)` | `Sql.Add db` | then a write that uses the number |
| `write.thenAdd add` | `Sql.Add db` | a write first |

Two adds in one write can't be said: the second's number is chosen when
its insert runs. Today they are two `save`s in a `Sql.transaction`.

## The sketch taken literally: one `then`

```
table.add make       : Sql.Add db Nat
write.asAdd          : Sql.Add db ()
add.then (a => next) : Sql.Add db b        -- next: a → Sql.Add db b
```

**`book`, `examples/accept/sql-made-keys.sw`**, the only add joined to
anything in the examples and the review programs:

```
-- today
def book (tracking owner: Text): Sql.Add Depot :=
  Parcels.table.add (Parcel.booked tracking owner)
    |> .then (parcel => Statuses.table.insert { parcel, kind = "booked" })

-- one `then`
def book (tracking owner: Text): Sql.Add Depot Nat :=
  Parcels.table.add (Parcel.booked tracking owner)
    |> .then (parcel => (Statuses.table.insert { parcel, kind = "booked" }).asAdd.answering parcel)
```

The write has to be turned into an add, and the number has to be handed
on by hand or `book` answers `()`. The library's own test of a write
before an add goes the same way:

```
-- today
Sql.Example.numbered.delete old |> .thenAdd (Sql.Example.numbered.add make)
-- one `then`
(Sql.Example.numbered.delete old).asAdd.then (() => Sql.Example.numbered.add make)
```

**`examples/accept/sql-service.sw`** has no add: its parcels and events
come with their numbers (`Parcels.table.insert booking.parcel`,
`deliver id` is a `set` then an `insert`). Nothing in it changes. The
same is true of the trial's service (`docs/reviews/library-loans`).

**The law that goes.** `Sql.Add.savedIs` says `after = add.does key
state`: one rewrite and the goal is about the tables as the write
changed them (SW-8003; it took `bookRecorded` from 14 proof lines to 7).
With `then` answering only `b`, `does: b → db → db` can't be written for
a chain: the first number is not in `b`. `savedIs` would hold of single
adds only, and `bookRecorded` would go back to taking `then` apart. That
is a law weaker.

So, taken literally: both programs that exist read worse, and one law is
lost. Not built.

## What does work: the answer is everything that was made

Keep the two joins with a write as they are, give the add an answer
type, and add the chain, whose answer is both:

```
table.add make                : Sql.Add db Nat
add.then (a => write)         : Sql.Add db a          -- as today
write.thenAdd add             : Sql.Add db a          -- as today
add.thenAdd (a => next)       : Sql.Add db (a, b)     -- new; next: a → Sql.Add db b
```

`book` and every program that exists are unchanged but for the type's
new argument (`Sql.Add Depot Nat`). A chain reads:

```
--| Books a parcel with its first event, each numbered by the database.
def book (tracking owner: Text): Sql.Add Depot (Nat, Nat) :=
  Parcels.table.add (Parcel.booked tracking owner)
    |> .thenAdd (parcel => Events.table.add (id => { id, parcel, kind = "booked" }))
```

and its theorems are about `Ok ((parcel, event), after)`.

**The laws.** `one-add.sw` checks the chain's definition with its two
proof fields, `savedIs` and `thenAddSaved`, on the type's meaning; the
rest are today's proofs with the answer where the number was, not
checked:

| Law | Today | With the answer type |
|---|---|---|
| `Sql.Add.Allows` | saved with a number no row had; refused for a cause with some such number | the same, with the answer where the number was |
| `Sql.Add.savedIs` | `after = add.does key state` | `after = add.does made state`, for a chain too: `does (a, b) = (next a).does b ∘ add.does a` |
| `Sql.Add.thenSaved`, `thenRefused`, `Sql.Write.thenAddSaved` | as they are | the same statements |
| `Sql.Add.thenAddSaved` (new) | | `∃ middle`, the first allowed `Ok (a, middle)` and the second allowed `Ok (b, after)` from `middle` |
| `runAllowed`, `addOnModel` | the model's choice is allowed | the same; `above` becomes `choose gap`, the first's number and then the second's on what the first left |

No statement is weaker and none gains a condition.

It is one type and not one `then`: three joins stay, because folding a
write's `()` into the answer (`(Nat, ())`) is what made the literal
version read worse. All three could be given one law file and the same
shape of proof, but they are three definitions.

## What building it costs

More than the meaning:

1. **What is sent becomes a script.** Today an add is `before`, one
   insert, `read`, `unfit`, `rest`: one stop to read a number. A chain
   stops once for each insert, so the add holds
   `Sql.Script a = Done a | Refused clash | Send steps next | Make insert read (number => next)`
   (a type of that shape checks), and `Sql.Live.adding` in
   `OverPostgres.sw` becomes its interpreter.
2. **The ability's operation can't carry the answer type.** An ability's
   operation has no type parameter of its own (tried: `put: Box a →
   {Keep} a` is E-UNKNOWN-NAME), so `Sql.add` would carry the add with
   its answer as the list of numbers made, and `Sql.Add.save` read the
   list back as `a` (a small class with instances for `Nat`, `()` and
   pairs). That touches `Sql/Ability.sw`: the operation, `Sql.onModel`
   and `Sql.recording`.
3. `Made.sw` and `MadeLaws.sw` rewritten, `AbilityLaws.sw`'s two add
   laws, the PostgreSQL tests' add, and the conformance harness's
   `performAdd`.

About two to three hours for an agent, and it should wait until the lane
in `Ability.sw` (SW-8054) is merged.

## Who wants it

No program here makes two numbers in one write. The proposal's
`docs/proposals/sql-ability/made-keys.sw.txt` does it as two `save`s in a
transaction, which reads well; what that form lacks is a law about the
pair of them as `Allows` gives for one add. If the guide's service
(SW-8051) wants a parcel and its first event both numbered by the
database, with a rule proved about every booking, that is the case for
building this. Otherwise it can wait for one.
