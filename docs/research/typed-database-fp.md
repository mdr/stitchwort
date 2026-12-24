# Typed database access in functional languages, and what has been proved about queries (SW-7950)

A survey for the question "how best to do typesafe DB / micro-ORM patterns
in FP", covering everything except Scala (SW-7949) and designs for
Stitchwort itself (SW-7951). It recommends nothing. Section 1 stands
alone; sections 2 to 5 are the detail; then what could not be verified,
and sources.

How it was made: four research passes read primary sources on 24 Dec 2026
(library docs and source, Unison Share, papers' own text). Quotations are
exact. **No code here was compiled**: it is adapted from each library's
documents, and comments mark what was assumed. The running example is
three tables: parcels (id, a unique tracking code, a courier that may be
null), couriers (id, name), events (id, parcel, kind, time).

## 1. The page that stands alone

### What the field looks like

- **Nobody proves application queries correct.** Typed libraries stop at
  "this query is well formed against the schema I wrote down". Verified
  work is about the database's side: what SQL means, whether two queries
  agree, whether a compiler keeps the meaning. The only theorems about a
  program's own queries are a few small ones in a 2026 Lean library.
- **The schema the types describe is almost never checked against the
  real database.** Squeal says so plainly: "Ensuring that your DB type
  reflects reality is your responsibility." Beam and rel8 have a check you
  may call. Only the libraries that ask the database at compile time
  close the gap, and they depend on a live database to build.
- **Unison has no query language.** Its cloud store is typed key-value
  tables. Indexes, unique keys and counts are kept by hand as extra tables
  written in the same transaction. Its best idea is not about data at all:
  a transaction is a block whose ability row lists what may happen inside
  it.
- **The theory of "one query, no hidden N+1" is real and uses effects.**
  Links marks code that cannot run in the database with one effect, and a
  theorem says everything else becomes a single SQL query. It does not yet
  cover grouping, ordering or nulls well.

### Six genuinely different ideas

**1. A transaction is a block, and its ability row is the whitelist
(Unison).** `transact : Database -> '{Transaction, Exception, Random,
Batch} a ->{Exception, Storage} a`. Reads and writes are operations of
`Transaction`; nothing else (no HTTP, no IO) type-checks inside. *Buys:*
no network call while holding a transaction, by type; rollback as the
handler's answer to an exception; retrying is safe because the block can
do nothing else; a test handler can run the block against a plain map.
*Costs:* almost nothing. It says nothing about what the queries mean.

**2. One record declaration, read in several modes (rel8, Beam).** A row
is `Parcel f`. With `f = Expr` it is a row of SQL expressions inside a
query; with `Result` it is the Haskell values that come back; with `Name`
it is the column names. A left join wraps the row: `MaybeTable Expr
(Courier Expr)` comes back as `Maybe (Courier Result)`, one null test for
the whole row, not a `Maybe` on every field. *Buys:* a micro-ORM's
ergonomics (records in, records out) with typed joins; aggregation scope
enforced because columns leave `aggregate` only through an aggregator.
*Costs:* higher-kinded records and type families; the column names are
still unchecked claims.

**3. The schema is a value, and query types depend on it (Squeal, "The
Power of Pi", lean-linq, Ur/Web).** A query's type carries the schema it
runs against and the row it returns: `RA : Schema → Set`, or Squeal's
`Query lat with db params row`. Column lookups are evidence found by the
type checker. A migration is typed by the schemas before and after
(`Definition db0 db1`), so a chain of migrations must end at the schema
the queries use. *Buys:* misspelt columns, wrong types, nullable-side
mistakes and aggregate-scope mistakes are all type errors; migrations and
queries cannot disagree. *Costs:* in Haskell, type-level programming with
famously hard errors. In a dependently typed language it is ordinary
programming (lists and membership proofs), and Lean and Idris libraries
do it. Still nothing ties the value to the live
database unless it is checked at connection, as "The Power of Pi" does.

**4. Queries are ordinary code, normalised to one SQL query; an effect
marks what cannot be sent (Links, T-LINQ).** Write comprehensions and
helper functions freely. The compiler inlines the helpers away and emits
one query. Code that cannot run in the database (recursion, IO) carries
an effect, `wild`, and a `query` block refuses it. *Buys:* a theorem that
a well-typed query of flat type becomes exactly one SQL query, so no
query-per-row can hide in a helper; abstraction is free. A nested result
costs one query per level of nesting, by another theorem. *Costs:* the
compiler must own a normaliser for a query fragment; the theory excludes
or only partly covers grouping, ordering, nulls and outer joins. lean-linq
reaches the N+1 guarantee differently: its `Db` monad counts database
operations in its type, so a loop of queries shows as a number.

**5. Let the database type the SQL (postgresql-typed, sqlx, lean-pgx).**
Write SQL as text. At compile time, or at start-up, ask PostgreSQL to
prepare the statement and read back the parameter and row types. *Buys:*
the whole of SQL, checked against the real schema, with no embedded
language to learn or to fall behind. *Costs:* a database at build time
(or checks deferred to start-up); postgresql-typed reports that the nulls
an outer join introduces "are not detected", so the nullable side is
declared by hand; nothing can be proved about text.

**6. A model of the store that runs, with proofs about the model and
tests against the engine (lean-linq, lean-pgx, Unison's local handlers,
Guagliardo and Libkin).** Give queries a meaning as pure functions over
in-memory tables. Prove things about that meaning. Check that the engine
agrees by running both on generated data. *Buys:* tests without a
database (Unison swaps `Cloud.main` for `Cloud.main.local`); a place for
theorems to live; an honest account of trust. *Costs:* a model of SQL
with nulls, bags and constraints is a research-sized artefact (the Coq
ones are whole research projects); the agreement with the engine is tested, never proved.

### Side by side

| | Schema lives in | Checked against the real database | Left join's missing side | Aggregate scope | One query guaranteed | Proofs |
|---|---|---|---|---|---|---|
| Unison Cloud | The type of a table handle | Never; a changed type fails at read | `Optional`, by hand | None: counters by hand | No queries | None |
| Unison Postgres client | SQL text and hand-written codecs | At run time, by failing | `Codec.optional` you choose | Not checked | You wrote it | None |
| rel8 | A record of column names | On request (`getSchemaErrors`) | `MaybeTable`, whole row | By construction | Yes: a `Query` is one statement | None |
| Opaleye | A table value | No check found | `MaybeFields` | By construction | Yes | None |
| Beam | Records, names from fields | On request (`verifySchema`) | Every field `Maybe` | Scope parameter | Yes | None |
| Squeal | A type; migrations typed | Never | Every column `'Null` | `'Grouped` index | Yes | None |
| Esqueleto | Persistent's entity file | Migration diff at run time | `Maybe (Entity a)` | Not checked | Yes | None |
| hasql-th | Your casts in the SQL | Syntax only | Your cast | Not checked | You wrote it | None |
| postgresql-typed | The live database | At compile time | Not detected | The database checks | You wrote it | None |
| lean-linq | A value indexing the types | Differential tests | Nullable in the type | Typed `groupBy ... into` | Counted in the type | Evaluator: limit, rollback, counts |
| lean-pgx | Generated from DDL | Each query, at run time | Not read | The database checks | You wrote it | `CHECK` validators; a constraint model |
| Ur/Web | Table declarations in the language | Not read | Not read | Not read | You wrote it (SQL syntax in the language) | None about queries |
| Links | Table values in the language | Not read | Not in the theory | Not in the theory | Yes, by theorem | Normalisation, on paper |

### What each idea would need from a language like ours

1. **Transaction as an ability block.** A thunk type with a closed
   ability row, and a handler that turns the block into begin, the
   statements, and commit or rollback. Nothing dependent. It needs the
   host to offer the connection underneath. The open question is what the
   block may contain beyond database operations (Unison allows `Random`
   and exceptions and nothing else).
2. **One record in several modes.** Either records parameterised by a
   type-level function over fields, or the ability to compute the three
   record types (expressions, results, names) from one description of the
   type. The second fits a language where libraries work from a
   description of a type instead of macros.
3. **Schema as a value.** Dependent types do the work: a schema is a list
   of named column types, a row type is computed from it, and a column
   reference needs a membership proof the checker finds by evaluation.
   It needs record or row types computed from a list with usable field
   access, decidable membership that reduces at check time, and good
   errors when it does not. Migrations typed by before and after need
   only that schemas are values.
4. **Normalisation and a "may run in the database" mark.** An ability row
   can play the part of `wild`: a `query` block takes a function whose
   row is empty, or holds only a database-reading ability. The harder
   need is the normaliser, which works on *terms*: the compiler, or a
   library with access to a function's code, must inline and rewrite a
   pure fragment into SQL. A library that only sees values must use an
   embedded language instead (rel8's way), and then the one-query
   property comes from construction, not a theorem. A language with
   totality checking could admit more than Links does: structural
   recursion over values known before the query runs. No source read
   here does that.
5. **The database types the SQL.** Either the compiler may talk to a
   database during a build, or a generator runs beforehand and writes
   declarations (lean-pgx), or the check moves to start-up: prepare every
   statement the program contains and compare the descriptions with the
   declared types. The start-up form needs only that the program can
   list its statements.
6. **A model with proofs.** Queries as data (an embedded syntax) with an
   evaluator written in the language, so theorems can be stated. Then a
   test harness that runs the same query against the engine and the
   evaluator. The size of the model is the cost; lean-linq shows a small
   one (no keys, no constraints) already supports useful theorems.

### Theorems others thought worth proving

| Theorem, in plain words | Who | How far |
|---|---|---|
| A query typed at schema `s` returns rows of `s` | "The Power of Pi", lean-linq, Squeal, Ur/Web | By construction in the types; holds only if the declared schema matches the database |
| A column reference exists, with the right type | lean-pq, lean-linq, *Functional Programming in Lean* | Evidence found at elaboration |
| The far side of a left join may be absent | rel8, Beam, Squeal, lean-linq | In the types, not a theorem; postgresql-typed cannot see it |
| A well-typed query becomes exactly one SQL query | Cooper; Lindley and Cheney; Cheney, Lindley and Wadler | Proved on paper for comprehensions, union and emptiness tests; the normalisation proof completed 2022; not grouping, ordering or nulls |
| A nested result costs one query per nesting level | Query shredding | On paper, for bags |
| A program makes at most `k` database calls | lean-linq | A count in the type, mechanised for its own monad |
| `LIMIT n` returns at most `n` rows | lean-linq | Mechanised, for its evaluator |
| A failed transaction leaves the store as it was | lean-linq | Mechanised, for its evaluator |
| Two queries return the same rows on every database | HoTTSQL, UDP, QED, SQLSolver, SeQLean | HoTTSQL and UDP mechanised (Coq, Lean) without nulls; QED and SQLSolver by solver, with nulls; SeQLean in Lean 4, nullable columns |
| An optimiser's rewrite keeps the meaning | Malecha et al., Q\*cert, HoTTSQL | Mechanised in Coq |
| Compiled query code computes what the query means | DBCert | Mechanised in Coq, with nulls and grouping, without `DISTINCT` or `ORDER BY` |
| SQL's three-valued logic can be compiled away | Guagliardo and Libkin; Ricciotti and Cheney | On paper, then mechanised in Coq |
| The formal meaning of SQL matches real engines | Guagliardo and Libkin | Tested, not proved: 100,000 random queries |
| A row passes the table's `CHECK` constraints | lean-pgx | Proof-producing validators for a subset |
| A store gives snapshot isolation | Mathiasen et al. | Mechanised for a key-value store |
| Every data access respects a policy; a migration does not weaken it | STORM; Scooter and Sidecar | Refinement types and a solver |

Missing from this list, because nobody was found doing it: a hand-kept
index or counter always agrees with its table; a unique-key insert's
"clashed" answer is the only way it can fail; a migration preserves the
data's meaning; an application function's result equals a specification
over the tables.

## 2. Unison

Read: `@unison/cloud` release 27.3.1 (27 Jul 2026) on Unison Share, and
the unison.cloud docs.

**The store.** A table is a typed name: `type Storage.Table k v = Table
Text`. An `OrderedTable k v` is a B-tree built from two tables, and the
docs say "Prefer OrderedTable over Table in your applications." Any value
can be stored with no codec: "There's no serialization code to write to
or read from a `Table`, and you can store any sort of value in a `Table`,
including functions or other `Table` values!" Nothing checks the handle's
type against what is stored.

**Abilities in the types.**

```unison
ability Storage.Transaction where
  tryRead.tx : Table k v -> k ->{Transaction} Optional v
  write.tx   : Table k v -> k -> v ->{Transaction} ()
  delete.tx  : Table k v -> k ->{Transaction} ()
Storage.transact : Database -> '{Transaction, Exception, Random, Batch} a ->{Exception, Storage} a
OrderedTable.read.tx    : OrderedTable k v -> k ->{Transaction, Exception} v
OrderedTable.tryRead    : OrderedTable k v -> k ->{Remote} Optional v
OrderedTable.rangeClosed.prefix : OrderedTable k v -> (prefix -> k -> Ordering) -> prefix -> prefix
                                  -> '{Remote, Stream (k, v)} ()
```

The block given to `transact` may use four abilities and no others. A
missing key is `Optional` with `tryRead` and an exception with `read`.
`Batch` groups reads into one round trip.

**Promises and limits.** "Reads get a consistent view of all tables
accessed ... as if run on a consistent snapshot of the database." "If an
exception occurs during the transaction block (or if you explicitly call
`abort`), the database will be left in its original state." A transaction
may update "100 records in total", each at most "400kb", "4MB" together.
Range reads outside a transaction "aren't read from a consistent
snapshot". The store is "backed by DynamoDB".

**Indexes** are by hand: "a common technique to support queries along
multiple axes is to build multiple `OrderedTable` which are all updated in
a single transaction." And: "Because we're not handing off our data to
something with a query plan optimizer, we need to start by defining
precisely how our application will be accessing the data."

**Testing.** `Cloud.run.local : '{IO, Exception, Cloud} a ->{IO,
Exception} a` runs the same program "locally without communicating with
the Unison Cloud". Local data lasts one run. There is also a pure handler
that makes a transaction a function from one map to the next
(`Storage.internal.runTransactionLocal`).

**Schema and migration.** The type's hash is the only schema, and the
store keeps none. "UCM will happily update the `users` term, but then
queries will fail at runtime since you have a different type in
persistent storage". Worse, "you really can't upgrade from an old
version of a type to its new version, since the old version of the type
is no longer available." The advice: "consider writing them as unique types with a
version indicator ... like `type db.v1.User = User Text`", and migrate by
copying: "Stream out the existing data from the old table ... writing it
into the new table"; "zero-downtime migration is not something we support
right now." A third-party library, `@nusentry/blueprint`, adds "Type-hash
enforcement at deploy, so a value type that changed without a migration
fails fast".

**The six tasks**, adapted from the `OrderedTable` docs:

```unison
type db.v1.Parcel = { id : ParcelId, tracking : Text, courier : Optional CourierId }
type Store = { db : Database,
  parcels : OrderedTable ParcelId Parcel,
  parcelByTracking : OrderedTable Text ParcelId,            -- the unique key, by hand
  parcelsByCourier : OrderedTable (CourierId, ParcelId) Parcel,
  couriers : OrderedTable CourierId Courier,
  eventsByParcel : OrderedTable (ParcelId, Nat) Event,
  eventCount : OrderedTable ParcelId Nat }                  -- the aggregate, by hand

-- a row by id
parcelById : Store -> ParcelId ->{Remote} Optional Parcel
parcelById s pid = OrderedTable.tryRead (Store.parcels s) pid

-- a filtered list: a range of an index table
parcelsOf : Store -> CourierId ->{Remote} [Parcel]
parcelsOf s cid = rangeClosed.prefix (Store.parcelsByCourier s) prefixOrdering cid cid
  |> Stream.map at2 |> Stream.toList

-- "left join": two reads in one snapshot; the missing side is Optional
parcelWithCourier : Store -> ParcelId ->{Transaction, Exception} (Parcel, Optional Courier)
parcelWithCourier s pid =
  p = OrderedTable.read.tx (Store.parcels s) pid
  (p, Optional.flatMap (OrderedTable.tryRead.tx (Store.couriers s)) (Parcel.courier p))

-- group with an aggregate: read the counter kept by addEvent
eventsFor : Store -> ParcelId ->{Remote} Nat
eventsFor s pid = OrderedTable.tryRead (Store.eventCount s) pid |> Optional.getOrElse 0

-- an insert that may clash
addParcel : Store -> Parcel ->{Exception, Storage} Either Text ()
addParcel s p = transact (Store.db s) do
  match OrderedTable.tryRead.tx (Store.parcelByTracking s) (Parcel.tracking p) with
    Some _ -> Left "tracking code already used"
    None ->
      OrderedTable.write.tx (Store.parcels s) (Parcel.id p) p
      OrderedTable.write.tx (Store.parcelByTracking s) (Parcel.tracking p) (Parcel.id p)
      Right ()

-- two writes in one transaction
addEvent : Store -> Event ->{Exception, Storage} ()
addEvent s e = transact (Store.db s) do
  OrderedTable.write.tx (Store.eventsByParcel s) (Event.parcel e, Event.id e) e
  n = OrderedTable.tryRead.tx (Store.eventCount s) (Event.parcel e) |> Optional.getOrElse 0
  OrderedTable.write.tx (Store.eventCount s) (Event.parcel e) (n + 1)
```

The uniqueness in `addParcel` holds only if two concurrent transactions
on the same key conflict. The docs read did not say whether they do.

**SQL from Unison.** `@runarorama/postgres` (2.5.1) is a wire-protocol
client "heavily inspired by the Skunk library for Scala". SQL is text;
parameters and rows are typed by hand-written codecs
(`typedQuery (Codec.text ~ Codec.optional Codec.text)` for the left
join); nothing checks them against the schema. Its transaction is again
an ability: `Postgres.transaction : '{g, Exception, Postgres,
Transaction} a ->{g, Exception, Postgres} a`. A SQLite binding by the
same author exists. No ORM or released query builder was found.

**What carries over, and what does not** (a judgement). Storing any value
without a codec depends on Unison owning the store and shipping code by
hash; its price is the migration story above. What carries to a language
that talks to PostgreSQL: the transaction block with a closed ability
row; `abort` as an exception the handler turns into rollback; testing by
swapping the handler; `Optional` for a missing row. The pure map-to-map
test handler carries only with a model of the database, which is small
for key-value tables and large for SQL.

## 3. Haskell

| Library | Read | A query's type | A row's type |
|---|---|---|---|
| rel8 | 1.8.0.0, Sep 2026 | `Query (Parcel Expr)` | `Parcel f`, fields `Column f T` |
| Opaleye | 0.10.8.0, May 2026 | `Select (Field SqlInt4, FieldNullable SqlText)` | Tuples or polymorphic records |
| Beam | 0.11.2.0, Dec 2026 | `Q be db s (ParcelT (QExpr be s))` | `ParcelT f`, fields `Columnar f T` |
| Squeal | 0.9.2.0, Dec 2024 | `Query lat with db params row` | A type-level list of named, nullable column types |
| Esqueleto | 3.6.0.3, Aug 2026 | `SqlQuery (SqlExpr (Entity Parcel))` | Persistent's generated `Parcel` |
| Hasql, hasql-th | 2.2.0.0, Dec 2026 | `Statement params result` | Whatever your decoder builds |
| postgresql-typed | 0.6.2.7, Aug 2026 | SQL text in a quasi-quote | Tuples inferred from the database |

**Left join.** rel8: `optional :: Query a -> Query (MaybeTable Expr a)`.
It carries a tag column because "SQL makes it impossible to distinguish
whether or not an outer join matched any rows based generally on the row
contents". Opaleye: the same with `MaybeFields`; the older `leftJoin` is
filed under "not recommended". Beam: `leftJoin_` makes "each field that
would normally have type `QExpr x` ... `QExpr (Maybe x)`". Squeal: every
column of the right side becomes `'Null`. Esqueleto: `Maybe (Entity a)`,
read with `?.`. postgresql-typed: "nullable result fields resulting from
outer joins are not detected and need to be handled explicitly."

**Aggregation scope.** rel8 and Opaleye: `aggregate :: Aggregator i a ->
Query i -> Query a`; a column can only come out through an aggregator, so
an ungrouped column cannot be selected. Beam: the grouped query runs in a
nested scope `QNested s`, and results must be built from `group_` and
aggregate values. Squeal: a type index, `'Ungrouped` or `'Grouped bys`,
with its own error: "Cannot use aggregate functions to construct an
Ungrouped Expression. Add a 'groupBy' to your TableExpression."
Esqueleto: `groupBy` is just an action in the monad, so the types do not
stop an ungrouped column (my reading of the type). One trap Opaleye
documents: aggregating an empty table without grouping, where "Postgres
returns a single row whereas Opaleye returns zero rows".

**Names, schema, and the real database.** rel8's `TableSchema` is a value
written by hand; a check exists (`getSchemaErrors`, in `rel8-internal`)
that "checks whether the provided schemas have the correct PostgreSQL
column names and types". Beam derives names from field names and
beam-migrate offers `verifySchema`: "Verify that the given, beam database
matches the actual schema". Beam's own caveat on nulls begins "assuming
your beam schema matches that of the database". Squeal: migrations are
`Definition db0 db1` with typed `up` and `down`, and "Squeal does not
provide any functionality for keeping your top-level DB type definition
in sync with your actual Postgres schema". Persistent generates types and
a migration from one entity file and diffs against the database when
run. hasql-th checks SQL syntax only; the types are casts you write.
postgresql-typed prepares each query against a live database at compile
time: "Your tables and other schema need to be created in your
development (compile-time) database before you compile your code."

**rel8**, adapted from the 1.8.0.0 haddock and cookbook:

```haskell
data Parcel f = Parcel
  { parcelId :: Column f Int64, trackingCode :: Column f Text
  , courierId :: Column f (Maybe Int64) }
  deriving stock Generic deriving anyclass Rel8able
-- Courier f {cId, cName} and Event f {eventId, eventParcelId, kind, at} likewise

parcelSchema :: TableSchema (Parcel Name)
parcelSchema = TableSchema { name = "parcels", columns = Parcel
  { parcelId = "id", trackingCode = "tracking_code", courierId = "courier_id" } }

parcelById :: Int64 -> Hasql.Statement () (Maybe (Parcel Result))
parcelById pid = runMaybe $ select do
  p <- each parcelSchema
  where_ (parcelId p ==. lit pid)
  pure p

eventsOfKind :: Text -> Hasql.Statement () [Event Result]
eventsOfKind k = run $ select do { e <- each eventSchema; where_ (kind e ==. lit k); pure e }

-- left join; run gives [(Parcel Result, Maybe (Courier Result))]
parcelsWithCourier :: Query (Parcel Expr, MaybeTable Expr (Courier Expr))
parcelsWithCourier = do
  p <- each parcelSchema
  c <- optional do
    c <- each courierSchema
    where_ (courierId p ==? nullify (cId c))
    pure c
  pure (p, c)

eventsPerParcel :: Query (Expr Int64, Expr Int64)
eventsPerParcel = aggregate1
  do pid <- groupByOn eventParcelId
     n   <- countStar
     pure (pid, n)
  (each eventSchema)

-- an insert that may clash: an empty list means it did
insertParcel :: Text -> Hasql.Statement () [Int64]
insertParcel code = run $ insert Insert
  { into = parcelSchema
  , rows = values [Parcel { parcelId = unsafeDefault, trackingCode = lit code, courierId = lit Nothing }]
  , onConflict = DoNothing (Just (OnIndex Index { columns = trackingCode, predicate = Nothing }))
  , returning = Returning parcelId }

-- two writes: one WITH statement in rel8's Statement monad
assignCourier :: Int64 -> Int64 -> Hasql.Statement () ()
assignCourier pid cid = run_ do
  _ <- update Update
    { target = parcelSchema, from = pure ()
    , set = \_ p -> p { courierId = lit (Just cid) }
    , updateWhere = \_ p -> parcelId p ==. lit pid, returning = NoReturning }
  insert Insert { into = eventSchema, onConflict = Abort, returning = NoReturning
    , rows = values [Event { eventId = unsafeDefault, eventParcelId = lit pid
                           , kind = lit "assigned", at = now }] }
```

Two admissions in rel8's docs: `unsafeDefault` "will cause a runtime
crash" if the column has no default, and in a `WITH` statement "the
side-effects of these sub-statements are not visible to other
sub-statements". A true multi-statement transaction is hasql-transaction's
`transaction :: IsolationLevel -> Mode -> Transaction a -> Session a`.

**Squeal**, adapted from the README and source (`dev` branch):

```haskell
type Schema =
  '[ "couriers" ::: 'Table ('[ "pk_couriers" ::: 'PrimaryKey '["id"] ] :=>
       '[ "id" ::: 'Def :=> 'NotNull 'PGint4, "name" ::: 'NoDef :=> 'NotNull 'PGtext ])
   , "parcels" ::: 'Table (
       '[ "pk_parcels" ::: 'PrimaryKey '["id"], "uq_tracking" ::: 'Unique '["tracking_code"]
        , "fk_courier" ::: 'ForeignKey '["courier_id"] "public" "couriers" '["id"] ] :=>
       '[ "id" ::: 'Def :=> 'NotNull 'PGint4
        , "tracking_code" ::: 'NoDef :=> 'NotNull 'PGtext
        , "courier_id" ::: 'NoDef :=> 'Null 'PGint4 ])
   , "events" ::: 'Table ( ... ) ]          -- id, parcel_id, kind, at: the same shape
type DB = Public Schema

setup :: Definition (Public '[]) DB         -- from the empty schema to DB
setup = createTable #couriers (serial `as` #id :* (text & notNullable) `as` #name)
          (primaryKey #id `as` #pk_couriers) >>>
        createTable #parcels ( ... ) ( ... :* unique #tracking_code `as` #uq_tracking :* ... ) >>> ...

parcelById :: Statement DB (Only Int32) Parcel
parcelById = query $ select Star (from (table #parcels) & where_ (#id .== param @1))

eventsOfKind :: Query '[] with DB '[ 'NotNull 'PGtext ] EventRow
eventsOfKind = select Star (from (table #events) & where_ (#kind .== param @1))

parcelsWithCourier :: Query lat with DB params
  '[ "tracking_code" ::: 'NotNull 'PGtext, "courier_name" ::: 'Null 'PGtext ]
parcelsWithCourier = select_
  (#p ! #tracking_code `as` #tracking_code :* #c ! #name `as` #courier_name)
  (from (table (#parcels `as` #p)
    & leftOuterJoin (table (#couriers `as` #c)) (#p ! #courier_id .== #c ! #id)))

eventsPerParcel :: Query '[] with DB params
  '[ "parcel_id" ::: 'NotNull 'PGint4, "n" ::: 'NotNull 'PGint8 ]
eventsPerParcel = select_ (#parcel_id `as` #parcel_id :* countStar `as` #n)
  (from (table #events) & groupBy #parcel_id)

-- the conflict target is the constraint's name, checked against the schema type
insertParcel :: Statement DB (Text, Maybe Int32) (Only Int32)
insertParcel = manipulation $ insertInto #parcels
  (Values_ (Default `as` #id :* Set (param @1) `as` #tracking_code :* Set (param @2) `as` #courier_id))
  (OnConflict (OnConstraint #uq_tracking) DoNothing) (Returning_ (#id `as` #fromOnly))

assignCourier :: Int32 -> Int32 -> PQ DB DB IO ()   -- PQ db0 db1: schema before and after
assignCourier pid cid = transactionally_ $ do
  executeParams_ assign (Just cid, pid)
  executeParams_ logEvent (pid, "assigned")
```

Squeal is the only library here where a unique constraint is part of the
type, so `OnConstraint #uq_tracking` cannot name a constraint that is not
declared. Its handbook admits the price: "You will mix up these operators
and get a confusing type error at least once."

**The rest, the left join only:**

```haskell
-- Opaleye: Select (ParcelFields, MaybeFields CourierFields)
do p <- selectTable parcels; mc <- optional (do c <- selectTable couriers; where_ (...); pure c); pure (p, mc)
-- Beam: c :: CourierT (Nullable (QExpr be s))
do p <- all_ (parcels db); c <- leftJoin_ (all_ (couriers db)) (\c -> ...); pure (p, c)
-- Esqueleto: [(Entity Parcel, Maybe (Entity Courier))]
select $ do (p :& c) <- from $ table @Parcel `leftJoin` table @Courier `on` (\(p :& c) -> ...); pure (p, c)
-- hasql-th: Statement () (Vector (Text, Maybe Text)); the "?" is your claim
[vectorStatement| select p.tracking_code :: text, c.name :: text? from parcels p left join couriers c on ... |]
-- postgresql-typed: types asked of the database; outer-join nulls declared by hand
[pgSQL|SELECT p.tracking_code, c.name FROM parcels p LEFT JOIN couriers c ON c.id = p.courier_id|]
```

## 4. Dependently typed and proof-based languages

### Lean 4

| Library | What it is | How a query is typed | What is proved | Alive |
|---|---|---|---|---|
| palladin/lean-linq | An embedded query language with drivers for SQLite, PostgreSQL, MySQL and SQL Server | The schema is a value that indexes the types of queries and rows | A few theorems about its in-memory evaluator | Created Jul 2026, last push 21 Nov 2026 |
| pb64-lean/lean-pgx | Generates Lean types and query runners from PostgreSQL DDL and literal SQL | Generated from the DDL; each query checked against a live database at run time | Validators for a subset of `CHECK`; a pure model of some constraints | Pre-release, 105 commits; date not shown |
| chrisflav/db | A client with models, migrations, SQLite and PostgreSQL | `@[model]` structures and a `query% do` notation | Nothing claimed | Last push 9 Oct 2026 |
| typednotes/lean-pq | libpq bindings with a `pq!` macro | A column reference carries a proof that the column is in the schema (`by decide`) | Nothing beyond that | Last push 15 Dec 2026 |
| leanprover/leansqlite | The official SQLite bindings | No schema typing; interpolated strings become prepared statements | Nothing | Last push 19 Dec 2026 |

lean-linq describes itself as "A type-safe, deeply-embedded SQL query DSL
for Lean 4 — language-integrated queries built from intrinsically-typed
GADTs". Its core type is `SqlExpr : Ctx → SqlType → Type`, so "ill-typed
SQL is unrepresentable". It is honest about where the proofs stop: "The
cardinality and operation-count theorems certify the in-memory semantics;
native agreement is checked through differential tests." The named
theorems are that `LIMIT` limits (`Query.run_limit_length_le`) and that a
failed transaction restores the starting state
(`DbP.transaction_failure`). Its `Db` monad carries a number in its type:
"The grade is simply the count of database operations, reads and writes
alike". A loop that queries once per row therefore shows in the type.

lean-pgx is the most careful about trust. It lists what is proved in Lean
(generated validators for a "conservative subset" of `CHECK` expressions,
and theorems about a pure model of unique, primary-key, foreign-key and
exclusion constraints), what is only checked at run time (each query's
prepared-statement description against the live database), and what is
trusted (PostgreSQL, the catalogue, its parser and generator). It says
attaching "does not turn a live PostgreSQL database into a proved Lean
logical state", and that it has no semantics of queries or transactions
yet.

The six tasks in lean-linq, adapted from its README (names changed; not
compiled; comments mark what the README does not show):

```lean
abbrev ParcelsS  : Schema := [("Id", .int), ("TrackingCode", .string), ("CourierId", .null .int)]
def parcels  : Table "parcels"  ParcelsS  := ⟨⟩      -- CouriersS, EventsS, couriers, events likewise
abbrev ShipDb : Ctx := { tables := [("parcels", ParcelsS), ("couriers", CouriersS), ("events", EventsS)] }

-- a row by id: no "exactly one" in the README, so a list of at most one
def parcelById := Query.from' (ts := ShipDb) parcels
  |>.where' (fun p => p["Id"] ==. 42) |>.limit 1

-- a filtered list
def delivered := Query.from' (ts := ShipDb) events |>.where' (fun e => e["Kind"] ==. "delivered")

-- left join: "Courier" is read back as Option String
def withCourier := query! ShipDb {
  from p in parcels
  leftJoin c in couriers on p["CourierId"] ==. c["Id"]   -- nullable = non-null: assumed
  select ![p["TrackingCode"].as "Code", c["Name"].as "Courier"]
}

-- group with an aggregate (the README shows sum; count is assumed)
def eventsPerParcel := query! ShipDb {
  from e in events
  groupBy ![e["ParcelId"].as "ParcelId"] into k, a
  select ![k["ParcelId"].as "ParcelId", a.count.as "Events"]
}

-- two writes in one transaction; the 2 in the type is the operation count
def register : Db ShipDb 2 (Nat × Nat) := db! {
  let r ← transaction {
    let a ← parcels.insert (ts := ShipDb)
      |>.value "Id" 1 |>.value "TrackingCode" "AB123" |>.valueNull "CourierId" |>.execInsert
    let b ← events.insert (ts := ShipDb)
      |>.value "Id" 1 |>.value "ParcelId" 1 |>.value "Kind" "created" |>.value "At" now |>.execInsert
    return (a, b)
  }
  return r
}
```

The insert that may clash has no typed answer in lean-linq: its schema
has no unique keys, and the README lists "returned/generated keys and
upsert" as next steps. chrisflav/db has one:
`HasModel.insertIfAbsent row`, which "Returns whether it was inserted",
plus `upsert` and a transaction in which "a nested call is a savepoint".

### Idris, Agda, F*

- **Idris 2:** stefan-hoeck/idris2-sqlite3 (last commit 30 Jun 2026) has
  "a domain-specific language (DSL) for writing correctly typed SQL
  queries and statements". Tables are values; a query carries its row
  type. Read through a summary, not the source.
- **"The Power of Pi"** (Oury and Swierstra, ICFP 2008, Agda) is where the
  schema-as-a-value idea is clearest. `Schema = List Attribute`; a query
  is `RA : Schema → Set`; `Product` needs evidence that the two schemas
  are disjoint, `Project` that one is a sub-schema. "An expression of type
  RA s corresponds to a query that will return a table with schema s". The
  real database is checked once, at run time, when connecting: "The only
  point where this Schema mismatch can occur is during a call to connect.
  Any subsequent queries using the Handle are safe." Nothing is proved
  about what a query means.
- **Agda, F\*:** no maintained library found for either.

### Ur/Web

Ur/Web (Chlipala) puts SQL in the language's own syntax and types it with
type-level records. A table is declared `table room : { Id : int, Title :
string }`, and `SELECT (room.Title) FROM room WHERE room.Id = {[id]}` is
an expression whose type is computed from the table's record type. The
aim is validity, not correctness: "static type-checking guarantees that
the generating process never produces invalid code", "without forcing
metaprogram authors to write proofs" (PLDI 2010). Query fragments "are
presented as abstract syntax trees, ruling out flaws like code injection
vulnerabilities" (POPL 2015). One more idea is worth noting: "Ur/Web
hides serialization failures completely. Any serialization failure in an
Ur/Web transaction execution undoes and restarts the transaction". Last
commit 8 Mar 2024: dormant.

### What has been proved about queries and databases

| Work | Proved | Model | Prover | Left to trust |
|---|---|---|---|---|
| Malecha, Morrisett, Shinnar, Wisnesky (POPL 2010) | "a lightweight, fully verified relational database management system": relational algebra, B+ trees, and optimisations "proven to respect both semantics and run-time cost" | Full text not read: set or bag, nulls unknown | Coq with Ynot | Not established |
| HoTTSQL / Cosette (PLDI 2017) | 23 rewrite rules; a decision procedure for conjunctive queries | Bags, as "functions from tuples to univalent types"; correlated subqueries, aggregation, indexes. No nulls | Coq with HoTT | The semantics itself: never compared with an engine |
| UDP (Chu et al., VLDB 2018) | Equivalence of query pairs from a small axiom set ("129 lines of Lean"); "automatically prove 62 of 68 correct ones" | Bags and sets, keys, foreign keys. No `CASE`, `NULL`, set `UNION` | Lean | The axioms; the SQL front end |
| Guagliardo and Libkin (VLDB 2017) | A semantics for "SELECT-FROM-WHERE queries with subqueries, set/bag operations, and nulls"; SQL and relational algebra equally expressive; three-valued logic not needed for this fragment | Bags with nulls. No grouping or aggregates | Paper; tested on 100,000 random queries against PostgreSQL and Oracle: "The results were always the same." | Pen-and-paper proofs |
| Ricciotti and Cheney (JAR 2022) | The same fragment mechanised, with lateral joins; three-valued semantics translated to two-valued; "a certified translation of its normal forms into SQL" | Bags with nulls. No grouping | Coq | The engine |
| Benzaken and Contejean (CPP 2019) | An executable semantics of SQL "with NULL values, functions, aggregates, quantifiers and nested, potentially correlated subqueries", equivalent to a bag algebra | Bags with nulls and aggregates | Coq | From search snippets only |
| Q\*cert (SIGMOD 2017) | Optimiser rewrites on a nested relational algebra proved as equivalences; compiler extracted | Nested relational algebra with environments | Coq | End-to-end theorem not established here |
| DBCert (OOPSLA 2022) | "the first mechanically verified compiler from SQL queries written in a canonical form to imperative code": the compiled code and the query agree "upto bag equality" on every valid instance | Nulls, three-valued logic, correlated subqueries, grouping. Not `DISTINCT`, `ORDER BY`, recursion | Coq | The parser, extraction, the JavaScript runtime |
| QED (VLDB 2024), SQLSolver (SIGMOD 2023), VeriEQL (OOPSLA 2024) | Query-pair equivalence by solver: QED "299 out of 444" Calcite pairs; VeriEQL bounded only | Bags, nulls, integrity constraints | SMT, not a proof assistant | The encodings and the solvers |
| SeQLean (arXiv, Oct 2026) | Two SQL translations of one question return the same rows on every database; facts about the data are hypotheses | SQL modelled as relational algebra | Lean 4 | The model |
| Mathiasen et al. (2025) | A multi-version key-value store meets snapshot isolation; "three weak isolation levels in separation logic" | A key-value store | Rocq with Iris | Not SQL |
| STORM (OSDI 2021) | Every data access respects a central, data-dependent policy | A refinement-typed ORM | LiquidHaskell | The ORM; policies, not results |
| Scooter and Sidecar (PLDI 2021) | A schema migration does not weaken the policies | A migration language | SMT | Not mechanised |

Three things stand out. Every mechanised result is about the *database's*
side: what SQL means, whether two queries agree, whether a compiler or an
optimiser keeps the meaning. None proves anything about an application's
own queries against its own schema, except lean-linq's small theorems
and the two policy works. Nulls came late: the mechanised semantics with
nulls read here date from 2019 to 2022, and HoTTSQL and UDP leave them
out. And every one of them trusts the real
engine: the nearest thing to closing that gap is Guagliardo and Libkin's
random testing against PostgreSQL and Oracle.

## 5. Language-integrated query and its theory

**The idea.** Write a query as an ordinary comprehension in the host
language, with ordinary functions for abstraction, and have the compiler
turn the whole expression into one SQL query. The research question is
when that is guaranteed.

**Links** answers with an effect. Lindley and Cheney (TLDI 2012): "A
single effect, called wild in Links, is assigned to any code that cannot
be run on the database as part of a query. In particular, general
recursion is wild, but lambda abstractions are not. We say that code is
tame if it does not have the wild effect." And: "A query expression query
e asserts that e must be tame and must have flat relation type." Flatness
is a kind, not an effect: "Subkinding statically enforces the constraint
that queries must return a list of records of base type." Effects are
rows, so a higher-order helper is polymorphic in whether it is tame:

```
filterEmployees = λp. query (for (e ← asList employees) where (p(e)) [⟨name = e.name⟩])
filterEmployees(λe. (e.salary < 20000))          -- tame: one SQL query
filterEmployees(λe. primes(e.salary) > 2000)     -- type error: primes is wild
```

Their Theorem 4 is that a term without the wild effect is strongly
normalising. Cooper's earlier paper states the claim that matters: "any
suitable expression translates to a single SQL query, where the
suitability is determined by a type-and-effect check." Two cautions.
Cooper notes that "the rewrite rules fail to preserve effects in
general", so the effect check comes first and only pure terms are
rewritten. And the strong-normalisation proof was completed only in 2020
to 2022: Ricciotti and Cheney write that "a previous proof attempt does
not deal correctly with rewrite rules that duplicate subterms".

**"A practical theory of language-integrated query"** (Cheney, Lindley,
Wadler, ICFP 2013) does it with quotation instead of an effect. A query
is a quoted term; the host language and the quoted language have separate
typing rules ("Recursion is only available in a host term ... The
database is only available in a quoted term"). The theorem, in the
paper's words: "Every quoted term of flat type can be normalised to a
term that is isomorphic to a single SQL query." Formally: "PROPOSITION 4
(Scylla and Charybdis). If ⊢ Q : T then there exists an S such that S =
norm(Q)." Scylla is failing to generate a query at all. Charybdis is the
query avalanche, where "a single host query generates a number of SQL
queries proportional to the size of the data": the N+1 problem. The
practical lesson is in the abstract: "Higher-order features prove useful
even for constructing first-order queries", because normalisation inlines
them away, so abstraction costs nothing. The theory "excludes sorting,
grouping, and aggregation". Against F#'s own LINQ: "F# 2.0 or F# 3.0 fail
on key examples where we succeed".

**Nested results.** Query shredding (SIGMOD 2014) "converts a query
returning nested data to a fixed number of SQL queries": as many as "the
number of collection type constructors in the result type", whatever the
size of the data. So "parcels, each with its events" is two queries by
theorem, never one per parcel.

**Where the theory stops.** Grouping: Okura and Kameyama (FLOPS 2020)
show "there exists a query with nested GROUP BY clauses which has no
equivalent query without nested one", and settle for one query that may
contain subqueries. Ordering: Kiselyov and Katsushima (2017) treat
`ORDER BY` and `LIMIT` as effects, because ranking "breaks the
distributivity laws of UNION ALL"; this is a second use of effects, to
say what a rewrite may move. Mixed set and bag queries: 2021. Nulls and
outer joins: none of these papers treats them.

**LINQ and F# in practice** show what happens without the check. EF Core
before 3.0 silently ran untranslatable parts in the client; since 3.0,
"When expressions in any other part of the query can't be converted to
either SQL or a parameter, an exception is thrown", at run time, on code
that type-checked. F#: "Only expressions that can be translated to SQL
are allowed in query expressions", enforced by an exception.

**Others.** QUEΛ (Suzuki, Kiselyov, Kameyama) embeds queries in OCaml
so that the query language and its rewrite rules are both "safely
user-extensible", keeping the one-query guarantee. sqlx (Rust) is the
opposite idea: "SQLx connects to your development DB at compile time to
have the database itself verify" SQL text.

## 6. What could not be verified

- **No code was compiled.** Assumed, beyond the comments: Squeal's `Only`
  as a parameter type and its unaliased `groupBy`; rel8's decoding of
  `MaybeTable` to `Maybe`; the quasi-quoter name for hasql-th and how
  postgresql-typed's nullable flag is written.
- **Unison:** the isolation level, and what happens when two transactions
  write the same key; whether the docs pages (footed 2025) are current;
  the body of the local handlers.
- **Squeal:** its Hackage haddocks returned 404, so everything is from
  the `dev` branch. **rel8:** whether `getSchemaErrors` is meant for
  users; its tutorial is stale. No library's documents make a claim about
  compile times.
- **Read only as abstracts or snippets:** Malecha et al. (model, nulls
  and trusted base unknown), Benzaken and Contejean, SQLSolver, Q\*cert's
  end-to-end theorem, idris2-sqlite3, Ur/Web's manual. Not read: SPES,
  Polygon, SQLCert, OCaml's Caqti, ppx_rapper, Petrol and sqlgg.
- **Venues** for Cooper (DBPL 2009), QUEΛ (PEPM 2016), Kiselyov and
  Katsushima (APLAS 2017) and Query lifting (ESOP 2021) are as commonly
  cited, not confirmed in the PDFs.
- **Links:** outer joins, and whether table declarations are checked
  against the database.
- **Absences are weak evidence:** no F\* database work, maintained Agda
  library, Isabelle semantics of SQL or verified ORM was found, each
  after one or two searches. Reservoir's search did not work, so newer
  Lean packages may exist.

## Sources

All read 24 Dec 2026. Paper titles are given where the text cites them.

- **Unison:** share.unison-lang.org/@unison/cloud (27.3.1: the `Storage`,
  `OrderedTable` and `Cloud.run.local` docs); unison.cloud/docs/
  general-storage-faqs, storage-schema-management,
  tutorials/schema-modeling, local-development, storage-solutions;
  unison-lang.org/blog/unison-cloud-open-source (8 Oct 2026);
  share.unison-lang.org/@runarorama/postgres, @runarorama/sqlite,
  @nusentry/blueprint.
- **Haskell:** hackage.haskell.org/package/rel8, github.com/circuithub/rel8
  (docs/cookbook.rst, rel8-internal's Table/Verify.hs),
  rel8.readthedocs.io; github.com/tomjaguarpaw/haskell-opaleye (Join.hs,
  Aggregate.hs, Table.hs); haskell-beam.github.io/beam/user-guide, hackage
  beam-migrate (`Database.Beam.Migrate.Simple`);
  github.com/morphismtech/squeal (README, squeal-core-concepts-handbook.md,
  source); github.com/bitemyapp/esqueleto; github.com/yesodweb/persistent
  (Sql/Migration.hs); github.com/nikita-volkov/hasql, hasql-th,
  hasql-transaction; github.com/dylex/postgresql-typed.
- **Lean, Idris, Agda, Ur/Web:** github.com/palladin/lean-linq,
  pb64-lean/lean-pgx, chrisflav/db, typednotes/lean-pq,
  leanprover/leansqlite; lean-lang.org/functional_programming_in_lean
  ("Typed Queries"); github.com/stefan-hoeck/idris2-sqlite3;
  webspace.science.uu.nl/~swier004/publications/2008-icfp.pdf;
  adam.chlipala.net/papers/UrPLDI10, /UrWebPOPL15.
- **Verified work:** gmalecha.github.io/publications (Malecha et al.,
  abstract); arxiv.org/abs/1607.04822 (HoTTSQL); 1802.02229 (UDP);
  2003.11331 (Ricciotti and Cheney, nulls); 2203.08941 (DBCert);
  2403.03193 (VeriEQL); 2611.33181 (SeQLean); 2501.14421 (Mathiasen et
  al.); pure.ed.ac.uk (Guagliardo and Libkin, "A formal semantics of SQL
  queries, its validation, and applications");
  vldb.org/pvldb/vol17/p3602-wang.pdf (QED); Auerbach et al., Q\*cert,
  SIGMOD 2017; usenix.org/conference/osdi21/presentation/lehmann (STORM);
  par.nsf.gov/servlets/purl/10228513 (Scooter and Sidecar).
- **Language-integrated query:** ezrakilty.net/pubs/dbpl-sqlizability.pdf
  (Cooper, "The script-writer's dream");
  homepages.inf.ed.ac.uk/slindley/papers/corelinks.pdf (Lindley and
  Cheney, "Row-based effect types for database integration") and
  /practical-theory-of-linq.pdf; arxiv.org/abs/1404.7078 (query
  shredding); 2011.13451 ("Strongly normalizing higher-order relational
  queries"); 2101.04102 ("Query lifting");
  logic.cs.tsukuba.ac.jp/~rui/flops2020-author-version.pdf (Okura and
  Kameyama); okmij.org/ftp/meta-programming/quel.pdf and /Sqr/sqr.pdf;
  links-lang.org/quick-help.html; hackage.haskell.org/package/DSH;
  learn.microsoft.com: ef/core/what-is-new/ef-core-3.x/breaking-changes,
  ef/core/querying/client-eval,
  dotnet/fsharp/language-reference/query-expressions;
  github.com/launchbadge/sqlx; github.com/agentm/project-m36.
