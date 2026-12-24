# How Scala's libraries give typed database access

**Status:** 24 December 2026, SW-7949, a research page. Evidence for a design, not a
design: nothing here is decided, and it does not defend the recommendations of
[typed-database.md](../proposals/typed-database.md). Sibling pages cover other languages
(SW-7950) and designs for Stitchwort (SW-7951). Everything was read on 24 Dec 2026 from the
libraries' own documentation, source, tests and issue trackers; versions are given where
each library is described. What could not be verified is in §8.

## 0. The page that stands alone

**The question.** A program and its database each hold a copy of the schema. Scala has
tried, for more than a decade and in a dozen libraries, to make the compiler keep queries and
that schema in step. This page sets seven of them to the same six tasks on one small
schema (parcels with a unique tracking code and a nullable courier, couriers, events) and
asks what each one's types really check.

**The short answer.** There are five different ideas. None of them, alone, checks a query
against the real database: the libraries that build queries from typed values trust a
description of the schema that somebody wrote by hand, and the libraries that do ask the
database are the ones where SQL is plain text.

### The five ideas

1. **SQL stays text; types sit at the edges** (doobie, Skunk, Anorm). You write the SQL.
   The library types the values going in and the rows coming out, and gives the whole
   thing an effect type. *Buys:* all of SQL, no surprise in what runs, a small library,
   no macros. *Costs:* the compiler knows no column: a fragment is text, rows are read by
   position, and a left join's `Option` is the programmer's claim. It is only safe with
   idea 5 beside it.
2. **Lifted values over a separate table description** (Slick). A table is described once
   more in the host language; a column is a value of type `Rep[Int]`; ordinary method
   calls build a query tree, and a query compiler writes the SQL at run time. *Buys:*
   queries are values that compose like collections, with every column name and type
   checked against the description. *Costs:* the schema is written two or three times;
   the types are heavy and their errors unreadable; the query compiler is a large, clever
   program whose SQL the user cannot predict (nested subqueries have been an open
   complaint from 2013 to an issue opened in October 2026).
3. **One record, read several ways** (ScalaSql; sqala and TyQL are relatives). The row is
   declared once over a type function, `Parcel[T[_]]`. With `T` the identity it is a row
   of plain values; with `T = Expr` it is the row inside a query; with `T = Column` it is
   the row on the left of an assignment. SQL is rendered at run time by a plain walk, on
   purpose without an optimiser. *Buys:* idea 2's checked, composable queries with one
   declaration and SQL you can predict; in 8,000 lines. *Costs:* `T[…]` on every field
   (hidden in a newer variant at the price of worse errors); `===` for `==`; SQL built on
   every call.
4. **Quoted code, turned into SQL while compiling** (Quill, ProtoQuill). You write
   ordinary Scala over plain case classes, `p.weightGrams > 1000`; a macro reads the
   syntax tree, normalises it and prints the SQL as a compiler message. *Buys:* the
   least to write, SQL known before the program runs, no cost at run time, and a
   normaliser with a theorem behind part of it (a flat query becomes one statement).
   *Costs:* it needs macros, deeply: the move to Scala 3 was a rewrite, and compile times
   are its users' first complaint. Only a subset of Scala means anything inside a quote,
   and the edge of that subset is invisible. A query whose tree is lost to the macro
   falls back to run time without saying so.
5. **Ask the database** (an axis more than a design; it combines with the others). Three
   moments: *when generating code* (Typr, Slick's and Quill's generators, jOOQ: the
   schema is read and the declarations written from it); *while compiling* (Quill's
   probing, Slick's `tsql`: a connection during the build); *when the statement is
   prepared or tested* (Skunk at every prepare, doobie in a test per query). *Buys:* the
   only check against what is really there, including types and, for doobie, nullability.
   *Costs:* a database at that moment. The compile-time form has not survived: Slick
   removed `tsql` to reach Scala 3, and ProtoQuill's hook is commented out.

Two smaller ideas are worth carrying: **names from the declaration spliced into written
SQL** (Magnum's `TableInfo`: `sql"SELECT ${u.firstName} FROM $u"`, so a rename breaks the
build but the SQL stays yours), and **SQL's own rules as type errors** (sqala refuses an
aggregate in `WHERE` or an ungrouped column beside an aggregate; every other library
leaves these to the database).

### The comparison

| | Slick 3.6 | Quill 4.8 / ProtoQuill 4.9 | ScalaSql 0.3 | doobie 1.0-RC | Skunk 2.0-RC | Magnum 2.0 | Typr |
|---|---|---|---|---|---|---|---|
| Idea | 2 | 4 | 3 | 1 + 5 | 1 + 5 | 1, names typed | 5, small 2 |
| Table declared as | `Table` class + case class | case class | `case class P[T[_]]` | nothing | a codec | annotated case class | generated from the database |
| Written twice | each column 2–3× | nothing in Scala | nothing in Scala | column list in every query | column types in every codec | nothing in Scala | nothing |
| A column in a query is | `Rep[T]` value | a field in quoted code | `Expr[T]` value | text | text | text, name from the type | typed value |
| Query's type | `Query[E, U, C]` | `Quoted[Query[T]]` | `Select[Q, R]` | `Query0[A]` | `Query[A, B]` | `sql"…".query[A]` | generated builder |
| Composes with types | yes | yes, inside quotes | yes | as text | as text; argument type computed | as text | whole rows only |
| Left join's other side | `Rep[Option[Row]]` | `Option[Row]` | `JoinNullable[Row]` | what you write | `.opt`, what you write | what you write | `Option[Row]` |
| `x = null` | SQL's: `Rep[Option[Boolean]]` | Scala's, rewritten; `===` for SQL's | both operators | in the SQL | in the SQL | in the SQL | not read |
| Checked against the real schema | no (`tsql` removed) | Scala 2 opt-in, compile time; Scala 3 no | no | a test per query: types and nullability | every prepare: types | no | at generation |
| SQL is made | at run time, by a query compiler | while compiling, normalised | at run time, direct | by you | by you | by you | by you, or small builder |
| Unique-key clash | exception | row count with `onConflictIgnore`, else exception (not verified) | row count with `onConflictIgnore`, else exception | exception; `Either` on request | exception with constraint name; needs a savepoint | exception (not verified) | not read |
| Transaction in types | `E with Transactional`, not enforced | by context: thread-local, or ZIO's environment | a `Txn` handle passed along | `ConnectionIO`, the boundary is `transact` | no: a resource on the session | `using DbTx`, enforced | the target library's |
| Tests without a database | SQL text only | SQL text (mirror context) | SQL text only | no | no | no | generated mocks, in-memory stubs |
| Macros | two small ones | the whole design | one, 160 lines | not central | not central | derivation, repositories | none (a generator) |

### What the evidence says, in seven findings

1. **Typed query builders check against a description, not the database.** Slick, Quill
   and ScalaSql all compile a query against a renamed or mistyped column if the
   declaration says so. The gap is closed only by generating the declaration (Slick's
   and Quill's generators, Typr) or by asking the database (doobie, Skunk).
2. **Checking when a statement is prepared is cheap and has lasted.** Skunk compares
   every decoder with what PostgreSQL reports, in one line of source, with no test to
   write. doobie's test adds nullability and a suggested fix for each column. Both
   connect at run or test time. Of the two that connected while compiling, one is removed
   and the other was not carried to Scala 3.
3. **Macros were the fragile part.** Quill needed a second implementation for Scala 3 and
   went two years between releases. Slick dropped a feature to port. ScalaSql's one small
   macro was still what held up its Scala 3 support. The library that covers the most
   SQL (window functions, `ON CONFLICT`, five databases) is the one with the least
   compile-time machinery, and its author credits the simplicity for that.
4. **Nobody models the clash.** A unique-key violation is an exception everywhere, or a
   row count of 0 with `ON CONFLICT DO NOTHING`. No library puts "this insert can clash
   on that key" in a type, and none knows which columns are unique.
5. **Left joins and null equality have no settled answer.** Three typings of the missing
   side (an `Option` of the whole row, a special `JoinNullable`, the programmer's word)
   and three meanings of `=` on nulls (SQL's in the type, Scala's by rewriting, both
   offered). Slick's whole-row `Option` is what forces its extra subqueries; ScalaSql's
   `.get` and Quill's `orNull` are unchecked casts.
6. **Almost nobody runs a query without a database.** The most on offer is the SQL text.
   Only Typr's small query language runs against in-memory stubs. Slick's own samples
   test on a different database (H2) from production.
7. **Transactions are rarely in the types, and when they are it is simple.** Slick's
   effect types are not enforced. What works is small: doobie's "a `ConnectionIO` runs on
   one connection, and `transact` is the boundary", and Magnum's "this function needs a
   `DbTx`".

### What each idea leans on, and whether Stitchwort has it

The Stitchwort column is my reading of the decisions and papers named; I ran nothing.
"[earlier paper]" is typed-database.md's own experiments, which I did not repeat.

| Idea | Leans on, in Scala | In Stitchwort |
|---|---|---|
| 1. SQL as text | a string literal with typed holes (`sql"… $x"`); a reader and writer per row type, found by type class and derived; an effect type for "on one connection" | Holes in literals: designed in checked-text.md, not decided. Readers from a type's description and a library's own mark, as `@[json]` does: decided (D4169, D4171). An ability is the natural `ConnectionIO`: a function whose row says `Sql` is doobie's rule, and a handler is `transact`. Nothing missing in kind. |
| 2. Lifted values, separate description | implicit conversions (a literal becomes `Rep`), implicit search over tuples (`Shape`), operators overloaded on `Rep`, a second class per table | The weakest fit. No implicit lifting. `<` between column expressions is a `Prop` and `==` a `Bool` [earlier paper], so conditions are methods. The second class is the duplication every later library removed. |
| 3. One record, several readings | a type parameter of kind `* -> *` on a record; a walk over the record's fields for each reading (ScalaSql: a macro; SimpleTable: a type computed from the class, `NamedTuple.From`) | A record over a type function checks today [earlier paper: `ParcelOf Option`, `ParcelOf Col`]. The walk is the open point: a description (D4169) of a record whose fields are `f Text` must give a typed column per field, which is the "field as a value" gap that paper names. With dependent types the SimpleTable route is native: a function from a description to the record type of expressions, with no macro and no match type. Pipes suit the collection style. |
| 4. Quoted code | macros that read the syntax of a block; inlining to carry the tree across definitions | Ruled out by the no-macros decision, and the evidence supports the decision. What is lost is SQL known at compile time. Part of that may be had another way [guess]: a query that is a closed value could be rendered by evaluation while checking, and Quill's one-statement theorem could be a proved property of a renderer instead of a paper's. |
| 5. Ask the database | a generator command; or the wire protocol's describe step; or a build-time connection | No language feature needed. D4174 (protocols in Stitchwort) gives the describe step, so Skunk's check at prepare is available. Comparing a type's description with a schema file as a theorem the compiler decides is typed-database.md's proposal [earlier paper]; no Scala library can state that. |
| Names spliced into SQL (Magnum) | a value per table carrying column names, from the class | Needs only the description plus holes in literals. The cheapest step up from idea 1. |
| SQL's rules as types (sqala) | type-level tags on expressions (aggregated or not, grouped or not) | Dependent types state these directly, and a theorem can say more than a tag: for example that a rendered query mentions only columns in scope. |
| A clash as a value | nobody does it | Needs the unique keys in the table's description. Then an insert's result type can depend on the table: this is where dependent types buy something no library here has. |

The detail follows: the schema and tasks (§1), Slick (§2), Quill (§3), ScalaSql (§4),
doobie (§5), Skunk (§6), the others (§7), what I could not verify (§8), sources (§9).
## 1. The schema, the six tasks, and how to read the code

```sql
courier(id PK, name TEXT)
parcel (id PK, tracking_code TEXT UNIQUE, courier_id NULL REFERENCES courier,
        weight_grams INT, created_at TIMESTAMP)
event  (id PK, parcel_id REFERENCES parcel, kind TEXT, at TIMESTAMP)
```

Tasks: **1** a row by id; **2** a filtered, ordered, limited list; **3** an inner join and
a left join; **4** events counted per parcel; **5** an insert that may clash on
`tracking_code`; **6** change one column and insert an event, in one transaction.

Every snippet is the library's own documented example with the names changed. The example
it follows is named in the research notes ([typed-database-scala/](typed-database-scala/)). **Only the ScalaSql snippets were compiled
and run** (§4); the others are adaptations that no compiler has seen. Quotes are exact and
carry the file or page they came from; "[summary]" marks a quote that reached me through a
page-summarising fetch and should be checked again before it is repeated in public.

## 2. Slick: lifted values and a query compiler

Read: the repository at tag `v3.6.1` (16 May 2025, the current stable release) and at
`main` (18 Dec 2026). 4.0.0-RC2 (7 Sep 2026) is the newest pre-release. Scala 3 since
3.5.0. Slick 4 changes how actions run (Future, Cats Effect or ZIO) and says the rest is
"**completely unchanged**" (`migrating-to-slick4.md`, main). Community-maintained.

```scala
case class Parcel(id: Long, trackingCode: String, courierId: Option[Long],
                  weightGrams: Int, createdAt: Instant)
class Parcels(tag: Tag) extends Table[Parcel](tag, "parcel") {
  def id           = column[Long]("id", O.PrimaryKey, O.AutoInc)
  def trackingCode = column[String]("tracking_code", O.Unique)
  def courierId    = column[Option[Long]]("courier_id")
  def weightGrams  = column[Int]("weight_grams")
  def createdAt    = column[Instant]("created_at")
  def * = (id, trackingCode, courierId, weightGrams, createdAt).mapTo[Parcel]
}
val parcels = TableQuery[Parcels]            // couriers, events: the same pattern

/*1*/ parcels.filter(_.id === id).result.headOption            // DBIO[Option[Parcel]]
/*2*/ parcels.filter(_.weightGrams > 1000).sortBy(_.createdAt.desc).take(20).result
/*3*/ events.join(parcels).on(_.parcelId === _.id)             // rows (Event, Parcel)
      parcels.joinLeft(couriers).on(_.courierId === _.id)      // rows (Parcel, Option[Courier])
        .map { case (p, c) => (p.trackingCode, c.map(_.name)) } // (String, Option[String])
/*4*/ events.groupBy(_.parcelId).map { case (pid, es) => (pid, es.length) }.result
/*5*/ ((parcels returning parcels.map(_.id)) += p).asTry        // Failure(SQLException) on a clash
/*6*/ (for {
        n <- parcels.filter(_.id === pid).map(_.weightGrams).update(grams)
        _ <- events.map(e => (e.parcelId, e.kind, e.at)) += ((pid, "reweighed", now))
      } yield ()).transactionally                               // then db.run(...): Future[Unit]
```

- **Declared.** A `Table` class with a `def` per column, a `*` projection and a
  `TableQuery`, usually beside a case class. Each column's name and type is written up to
  three times. The compiler checks the case class against `*`; nothing checks either
  against the database. The way out is `slick-codegen`, which writes all of it from a live
  database, "run before every compilation or manually in sbt" (`code-generation.md`).
- **Columns.** A lifted type, `Rep[T]`, built by ordinary methods and implicits: "you are
  not working with standard Scala types but with types that are *lifted* into a `Rep` type
  constructor" (`queries.md`). No macro reads the query. Records are held together by a
  type class, `Shape`. The cost is `===` for `==`; in Slick 3 a mistaken `==` compiles and
  "becomes `where false`", and Slick 4 makes it an error.
- **Query type.** `Query[E, U, C]`: the lifted row, the plain row, the collection. It is a
  value and composes: "Subqueries can be simply composed, where the types work out, just
  like any other Scala code" (`sql-to-slick.md`). A reusable filter is a function to
  `Rep[Boolean]`. The docs admit "the signatures for these methods are very complex".
- **Null.** `Option`, with the database's logic kept in the type: a comparison with a
  nullable column is `Rep[Option[Boolean]]`, and "`None === None` evaluates to `None`.
  This behaviour may change in a future major release" (`schemas.md`). A left join wraps
  the *whole* right row in `Option`, which "goes a bit further than the SQL semantics"
  (`sql-to-slick.md`), and that wrapper is what forces extra subqueries (issue #1413).
- **Unchecked.** The declaration against the schema. For-comprehension joins: "If a monadic
  join cannot be properly translated, it will fail at runtime." A `groupBy` with no
  aggregating `map` (issue #490, open since 2013). Features a database lacks (#516). A
  clash on a unique key: there is no typed `ON CONFLICT`; `insertOrUpdate` works on the
  primary key only, and on PostgreSQL is an update followed by an insert-where-not-exists
  that "may still fail due to concurrent updates" (`PostgresProfile.scala`). An update can
  set only literal values: `set weight = weight + 1` is issue #497, open since 2013.
- **Against the real schema.** Nothing, now. The `tsql` interpolator connected to a
  database while compiling and typed the SQL; it was removed in 3.5.0 as the price of
  Scala 3 ("Remove macros from Plain SQL interpolators. This sacrifices `stripMargin` and
  `tsql`", PR #2696). The 3.6.1 manual still describes it.
- **SQL.** Written by Slick's run-time query compiler, with generated aliases (`select
  x2."COF_NAME", x3."SUP_NAME" from "COFFEES" x2 inner join "SUPPLIERS" x3 on …`). The user
  does not shape it. Needless nesting is the old complaint: `table.length` once made
  "three nested selects" (#489, 2013), the compiler was rewritten for 3.1, and issue #3888
  (Oct 2026, open) again tracks "the cases where Slick wraps parts of a query in nested
  subqueries that the SQL doesn't need … some databases plan such queries much worse".
- **Written SQL.** `sql"… $x …".as[(String, String)]`, values bound, rows read by position.
  It is still a `DBIO`, so it joins a transaction. Lost: "If you have a syntax error in a
  statement or the types don't match up between the database and your Scala code, this
  cannot be detected at compile-time" (`sql.md`).
- **Tests.** A real embedded database (in-memory H2 in Slick's own samples). There is no
  interpreter or fake. Only the SQL text can be looked at without one
  (`q.result.statements`). H2 then stands in for PostgreSQL with different SQL.
- **Effects.** Everything runnable is `DBIOAction[R, S, E]`; `E` is a phantom type of
  `Read`, `Write`, `Schema`, `Transactional`. "The standard Slick back-ends do not restrict
  the evaluation of actions based on effects" (`Effect.scala`): they inform, nothing
  enforces them. A transaction is a method on the value, `.transactionally`. Errors are
  untyped exceptions inside the `Future`.
- **Errors and compile time.** One message covers three causes and names no column: "No
  matching Shape found. Slick does not know how to map the given types. Possible causes: T
  in Table[T] does not match your * projection, you use an unsupported type in a Query
  (e.g. scala List), or you forgot to import a driver api into scope" (`Shape.scala`).
  More than 22 columns needs an HList (#3051, open for Scala 3). Query compilation also
  costs at run time: forget `Compiled` and "query times and CPU usage can increase
  drastically" (`cookbook.md`). No current compile-time measurement found.
- **In hindsight.** Zeiger, 2013: "I think we should consider a redesign and
  reimplementation of all relational phases in the query compiler" (#489). The maintainers'
  recent changes read as corrections: `==` refused, the bespoke thread pool removed, the
  `ExecutionContext` argument removed. No design retrospective by the authors was found.

## 3. Quill and ProtoQuill: quoted code, compiled while compiling

Read: `zio-quill` at `master` (23 Dec 2026) and the ProtoQuill README. Quill for Scala 2:
4.8.5 on Maven Central (24 Nov 2024). ProtoQuill for Scala 3, a separate rewrite: 4.9.0
(27 Oct 2026), two years after 4.8.6. A fork appeared in March 2026 because "the core
maintainers have left the project" (its author's words); one contributor has revived the
original since November, and the two repositories were merged on 22 Dec 2026.

```scala
case class Parcel(id: Long, trackingCode: String, courierId: Option[Long],
                  weightGrams: Int, createdAt: Instant)     // that is the whole declaration
val ctx = new PostgresJdbcContext(SnakeCase, "ctx"); import ctx._

/*1*/ def byId(id: Long) = quote { query[Parcel].filter(p => p.id == lift(id)) }
      ctx.run(byId(42L)).headOption                          // run gives List[Parcel]
/*2*/ quote { query[Parcel].filter(p => p.weightGrams > lift(min))
                .sortBy(p => p.createdAt)(Ord.desc).take(20) }
/*3*/ quote { query[Event].join(query[Parcel]).on((e, p) => e.parcelId == p.id) }
      quote { query[Parcel].leftJoin(query[Courier])
                .on((p, c) => p.courierId.exists(_ == c.id)) } // List[(Parcel, Option[Courier])]
/*4*/ quote { query[Event].groupByMap(e => e.parcelId)(e => (e.parcelId, count(e.id))) }
/*5*/ ctx.run(quote { query[Parcel].insertValue(lift(p)).onConflictIgnore(_.trackingCode) })
                                                              // Long: 1 inserted, 0 on a clash
/*6*/ ctx.transaction {                                       // a thread-local connection
        ctx.run(query[Parcel].filter(_.id == lift(pid)).update(_.weightGrams -> lift(grams)))
        ctx.run(query[Event].insertValue(lift(Event(0L, pid, "reweighed", now))))
      }
```

In ProtoQuill each `val q = quote {…}` becomes `inline def q = quote {…}`.

- **Declared.** A plain case class, and a naming rule (`SnakeCase`) or `querySchema[T]("t",
  _.field -> "column")`. Nothing is written twice in Scala. Keys, uniqueness and
  references are declared nowhere. A code generator from JDBC metadata exists (Scala 2.13).
- **Columns.** Quoted code. `p.weightGrams > 1000` is `Int > Int`, ordinary Scala; a macro
  reads the syntax tree of the `quote` block and turns it into Quill's own tree. "Quill
  parses each quoted block of code (quotation) at compile time" (README). Run-time values
  enter by `lift(x)`. There is no `Rep[T]` and no `T[_]`.
- **Query type.** `Quoted[Query[T]]`. It composes inside quotes: quoted values, quoted
  functions, and in Scala 3 plain `inline def`s shared with ordinary code. The catch is how
  the tree travels. Scala 2: "Quill uses a type refinement to store the quotation's AST",
  so writing the type out loses it: `val q: Quoted[Query[Circle]] = quote {…}` then
  `ctx.run(q) // Dynamic query`. Scala 3: a `val` instead of an `inline def` does the same.
  A dynamic query is built at run time instead, silently: the only sign is an info message
  shown while macro logging is on, and Ioffe's 2022 issue to make it an error is still
  open (protoquill #156). One report measured a dynamic query "45 times longer" (#2040).
- **Null.** `Option`, with `exists`, `forall`, `isDefined`, `map`, `getOrElse`. `==` means
  Scala's: `r.status == r.otherStatus` becomes `r.status IS NULL AND r.otherStatus IS NULL
  OR r.status = r.otherStatus`; `===` from `extras` gives SQL's. Underneath, "Quill tries
  to rely on the null-fallthrough behavior that is ANSI standard", which "is not true of
  all databases (e.g. Oracle)". The meaning has changed once: "the behavior of Optionals
  has recently changed to include stricter null-checks". A left join gives `(A,
  Option[B])`, and "only the `map` and `flatMap` methods are available on outer-joined
  tables … You cannot null-check a whole table!"
- **Unchecked.** The case class against the schema. Grouping: "an exception will be thrown
  by the database. Quill does not (yet!) protect the user in this situation." Mixed join
  styles fail at run time with "Found an `ON` table reference of a table that is not
  available". Anything in `infix`. Everything in a dynamic query.
- **Against the real schema.** Scala 2 has an opt-in: "Query probing validates queries
  against the database at compile time, failing the compilation if it is not valid … This
  feature is disabled by default", and it needs a connection while compiling and the
  context "in a separate compilation unit". In the Scala 3 code the hook is commented out
  (`// def probe(statement: String): Try[_]`); I found no maintainer statement about it.
- **SQL.** The compiler prints it: `ctx.run` "translates it to the target language at
  compile time, emitting the query string as a compilation message" (README), and it can
  be logged to a file with the source position. It is flat by design: "Quill normalizes
  the quotation and translates the monadic joins to applicative joins, generating a
  database-friendly query that avoids nested queries." The normaliser follows Cheney,
  Lindley and Wadler's "A Practical Theory of Language-Integrated Query" (ICFP 2013),
  whose theorem is that every quoted term of flat type "can be normalised to a term that
  is isomorphic to a single SQL query". Quill's docs say where that stops:
  "Unfortunately, the paper doesn't cover all SQL features supported by Quill. Some
  additional transformations were added". Grouping, sorting, limits and outer joins are
  outside the proved part.
- **Written SQL.** `sql"MY_FUNCTION($i)".as[Int]` inside a quote, or a whole query
  `.as[Query[(Int, String)]]`. The type is taken on trust, and the query is wrapped:
  "the result query is nested. It's required since Quill is not aware of a query tree and
  cannot safely unnest it."
- **Tests.** Mirror contexts: "Instead of running the query, the mirror context returns a
  structure with the information that would be used to run the query." They show the SQL
  and its bindings. They do not run the query on data.
- **Effects.** The query has none; the context's `run` decides. Blocking JDBC returns the
  value and keeps the transaction in a thread-local. ZIO: "the result of a `run` call is
  `ZIO[DataSource, SQLException, T]`". With doobie it is `ConnectionIO`. Scala 2 also has
  Quill's own `IO[T, Effect.Write with Effect.Read]`.
- **Errors and compile time.** The docs open with: "Quill will probably make the slow
  scala compiler even slower". Users: "our project takes a little over two minutes to
  compile … most of the time is taken by Quill" (32 tables, 134 selects; #2807, 2023); a
  maintainer: "Lots of people are suffering from these compilation times." Scala 3: one
  file "2 min 49 sec" (protoquill #619); the fix in 4.9.0 found "~30 implicit searches"
  for a 10-field class and caches "completely bypassed", and took one user's build from
  412 s to 281 s (#783). The parser's catch-all error is `Tree '…' can't be parsed to
  'Ast'`.
- **In hindsight.** Ioffe on the rewrite (2020): "Scala 2 macros are very deeply embedded
  into Quill and at this point, it would be impossible to move them out"; decoupling
  quotes from a context "removes the need for the annoying cake patterns". His later
  Kotlin library, ExoQuery, is a compiler plugin that marks dynamic queries explicitly
  (`@SqlDynamic`). ScalaSql's author, who ran Quill in production: "when Quill doesn't
  work, it fails hard: it generates SQL you didn't expect … Or it crashes with some
  obscure macro compile-time query-optimization error", and "You can perform .<tab>
  completion on a String in Quill and see a hundred different operations, but only 7 of
  them are actually valid".

## 4. ScalaSql: one record, read three ways

Read: the repository at tag `0.3.2` (3 Sep 2026), its `docs/design.md`, and the author's
announcement (15 Jan 2024). Scala 3 only since 0.3.1 (April 2026). 8,106 lines of
non-test Scala. Its own warning: "be aware you may hit bugs or missing features!"

```scala
case class Parcel[T[_]](id: T[Int], trackingCode: T[String], courierId: T[Option[Int]],
                        weightGrams: T[Int], createdAt: T[LocalDateTime])
object Parcel extends Table[Parcel]          // the whole declaration; Courier, Event alike

/*1*/ db.run(Parcel.select.filter(_.id === 1).single)                // Parcel[Sc]; throws unless one row
/*2*/ db.run(Parcel.select.filter(_.weightGrams > 500).sortBy(_.createdAt).desc.take(10))
/*3*/ db.run(Parcel.select.join(Courier)(_.courierId === _.id))      // Seq[(Parcel[Sc], Courier[Sc])]
      val q: Select[(Parcel[Expr], JoinNullable[Courier[Expr]]), (Parcel[Sc], Option[Courier[Sc]])] =
        Parcel.select.leftJoin(Courier)(_.courierId === _.id)
      db.run(q.map { case (p, c) => (p.trackingCode, c.map(_.name)) }) // Seq[(String, Option[String])]
/*4*/ db.run(Event.select.groupBy(_.parcelId)(_.size))               // Seq[(Int, Int)]
/*5*/ db.run(Parcel.insert.columns(_.trackingCode := "A1", _.courierId := Option.empty[Int],
               _.weightGrams := 10, _.createdAt := now)
             .onConflictIgnore(_.trackingCode))                      // Int: 0 on a clash
/*6*/ dbClient.transaction { db =>
        db.run(Parcel.update(_.id === 1).set(_.weightGrams := 750))
        db.run(Event.insert.columns(_.parcelId := 1, _.kind := "reweighed", _.at := now))
      }
```

Compiled and run by the research agent (Scala 3.7.1, ScalaSql 0.3.2, in-memory SQLite).

- **Declared.** One case class over a type function, and a one-line companion. "This
  allows us to re-use the same case class to represent both database values (when `T` is
  `scalasql.Expr`) as well as Scala values (when `T` is `scalasql.Sc`)" (tutorial); `type
  Sc[T] = T`. A third reading, `Parcel[Column]`, is what `insert.columns`, `update` and
  `onConflict` lambdas get, so only a real column can be assigned, and `:=` forces the
  value's type. The author's reason: "any "lifted" DSL has this issue, not just SLICK …
  you have to define your schema 2-3 times … The only cost is a small amount of
  boilerplate defining each case class with a T[_]". Still written twice: the database's
  own DDL, by hand. Keys and uniqueness are not declared.
- **Columns.** The higher-kinded record, plus one small macro (160 lines) that reads the
  class's constructor and writes four functions: the field names, the per-field readers,
  and builders for `V[Expr]`, `V[Sc]` and `V[Column]`. It reads the declaration, never
  the query. Operations on `Expr[T]` are extension methods chosen by `T` and imported
  with the dialect, so completion offers only what turns into SQL. The centre is a type
  class, `Queryable[Q, R]`, saying a query shaped `Q` returns an `R`.
- **Query type.** `Select[Q, R]`, an immutable value; also `Update`, `Insert`, `Delete`.
  It composes: a select is usable "anywhere you would use a table", as a join's side, in
  `contains` (`IN`) or `nonEmpty` (`EXISTS`). A reusable filter is `def heavy(p:
  Parcel[Expr]): Expr[Boolean]` (compiled). A hole: `flatMap` with a body that is not a
  join renders invalid SQL, "a known limitation" (issue #4).
- **Null.** `T[Option[V]]`. Two equalities, both offered: "`a === b` … (Scala equality);
  `` a `=` b `` … (SQL equality)", the first rendered `IS NOT DISTINCT FROM`. Option
  operations vanish in the SQL and lean on null spreading: `d.myInt.map(_ + 10)` is
  `(opt_cols0.my_int + ?)`. `.get` is an unchecked cast, so an `Expr[Int]` can be null at
  run time. The left join's side is its own type, `JoinNullable[Q]`, with four methods,
  and becomes `Option` on reading (all its columns null means `None`). In the compiled run
  `_.courierId === _.id` (nullable against not) rendered a plain `=`; why was not traced.
- **Unchecked.** The case class against the schema. `.single`'s row count (an assertion).
  A clash without `onConflict` (the driver's exception; the library's own test is
  `assertThrows[Exception]`). The conflict column is checked to be a column, not a unique
  one. Arithmetic across number types (#103: Int × Double typed `Expr[Int]`, fails in
  PostgreSQL). The design says so: "ScalaSql's type safety is not 100%. Databases often
  have very different type systems". What is checked is the dialect: `onConflictIgnore`
  exists only where the database has it.
- **Against the real schema.** Nothing: no connection while compiling, no check call, no
  generator. Non-goal 6: "DDL statements … are out of scope and will need to be managed
  separately (e.g. by a tool like FlyWay)".
- **SQL.** Rendered at run time on every `db.run`, by walking the query objects. Goal 7:
  "translates Scala expressions to SQL queries in a straightforward manner, without
  complex query optimizations or transformations. This makes it easy to predict what
  query your ScalaSql code will generate". Output is plain: `SELECT city0.name AS res_0,
  city0.population AS res_1 FROM city city0 ORDER BY res_1 DESC LIMIT ? OFFSET ?`. A
  subquery appears only where SQL needs one. Why not at compile time (non-goal 2): "Not
  because I don't want it … But because compile-time query generation adds enough
  complexity that I wouldn't able to implement it in a reasonable timeframe".
- **Written SQL.** Three levels. A typed function inside the query language: `def
  rawToHex(v: Expr[String]): Expr[String] = Expr { implicit ctx => sql"RAWTOHEX($v)" }`,
  which keeps composition and trusts the stated type. A whole statement:
  `db.runSql[Seq[Parcel[Sc]]](sql"SELECT * FROM parcel WHERE id = $id")`, values bound,
  rows read by position. A raw string. The design expects this: "90% coverage of common
  SQL APIs, user-extensible to handle the rest".
- **Tests.** For users, only the SQL text (`db.renderSql(q)`) without a database. The
  library's own suite is the interesting part: every case states the query, the exact
  SQL expected per database, and the result; it runs on five real databases in Docker;
  and the 13,337-line reference manual is generated from those cases.
- **Effects.** None in the core: `db.run(q): R` blocks, and failures are exceptions.
  Non-goal 1: "ScalaSql doesn't know about any of that … Anyone who wants something
  different can wrap as necessary." A transaction is a block given a `DbApi.Txn` handle,
  and a function that needs one takes that handle as a parameter. Users of effect
  libraries pushed back (#99): 0.3.0 added `allocate()` and 0.3.2 a ZIO module where
  `type DbOp[+A] = ZIO[ZDbTxnApi, DbException, A]`.
- **Errors and compile time.** No compile-time figures found. Errors are good until the
  machinery shows: `_.rating = 3` for `:=` gives "value rating is not a member of …
  Record[City, scalasql.query.Column]" although "the field is there" (#91); a missing
  instance gives "No given instance of type scalasql.core.Queryable[…InsertColumns[[T[_$2]]
  =>> …MapOver[Playground.Test, T], …], R]" with "a match type could not be fully reduced"
  (#92). Both come from SimpleTable, below. In the compiled run, one type name missing
  from an import produced three unrelated-looking `Queryable` and `TypeMapper` errors.
- **In hindsight.** Users found `T[_]` on every field heavy, so Scala 3.7 got
  `SimpleTable`: a plain `case class City(id: Int, …)`, with a `Record[City, Expr]` inside
  queries whose fields come from `NamedTuple.From[City]`, "1:1 with the class definition
  and doesnt need macros to create" (its author's post, 31 May 2025). It is the same
  design with the type function hidden behind a match type, and the match type is where
  the errors above and the failure on opaque types (#98) come from. The author also
  concedes "we lose Quill's zero-runtime-overhead performance".

## 5. doobie: SQL as text, checked by a test against the database

Read: the docs on main and the release list. v1.0.0-RC14 (15 Nov 2026), "the last before
1.0.0". Scala 2.12, 2.13 and 3. JDBC, any database. Snippets adapted, not compiled.

```scala
case class Parcel(id: Long, trackingCode: String, courierId: Option[Long],
                  weightGrams: Int, createdAt: LocalDateTime)   // fields matched by position
/*1*/ sql"""select id, tracking_code, courier_id, weight_grams, created_at
            from parcel where id = $id""".query[Parcel].option        // ConnectionIO[Option[Parcel]]
/*2*/ (fr"select … from parcel" ++ whereAndOpt(minWeight.map(w => fr"weight_grams >= $w"))
        ++ fr"order by created_at desc limit $n").query[Parcel]       // Query0[Parcel]
/*3*/ sql"select p.…, c.id, c.name from parcel p left join courier c on c.id = p.courier_id"
        .query[(Parcel, Option[Courier])]          // the programmer writes the Option
/*4*/ sql"select parcel_id, count(*) from event group by parcel_id".query[(Long, Long)]
/*5*/ sql"insert into parcel (…) values ($code, $grams, now())".update
        .withUniqueGeneratedKeys[Long]("id")
        .attemptSomeSqlState { case sqlstate.class23.UNIQUE_VIOLATION => s"duplicate $code" }
                                                   // ConnectionIO[Either[String, Long]]
/*6*/ (for { _ <- sql"update parcel set weight_grams = $g where id = $id".update.run
             _ <- sql"insert into event (…) values ($id, 'reweighed', now())".update.run
       } yield ()).transact(xa)                    // IO[Unit]
```

- **Declared, columns.** No table. A case class per row shape and the column list in every
  statement, matched by position. Type classes (`Get`, `Put`, `Read`, `Write`) are chosen
  by the Scala type; `$x` becomes a `?` parameter.
- **Query type.** `Fragment` is text plus parameters and composes by `++`; `Query0[A]`
  adds the row type. A reusable filter is a function to a `Fragment`. Composition is
  textual: a fragment has no column or row type, so nothing checks that a filter names
  columns the query has.
- **Null.** Only at the edge. A null read into a non-`Option` type throws at run time:
  "SQL `NULL` read at column $index … but mapping is to a non-Option type; use Option
  here." SQL's logic stays in the SQL.
- **Against the real schema: the one thing doobie adds.** A query value holds its SQL,
  its parameter types and its row type, so "it is straightforward to prepare the
  statement, pull the `ResultsetMetaData` and `DatabaseMetaData` and work out whether
  things are aligned correctly". It is a test, one line a query (`check(q)`), and needs a
  live database. Its report, from the docs:

  ```
  ✕ C01 code       CHAR     (bpchar)  NOT NULL  →  Int
    CHAR (bpchar) is ostensibly coercible to Int according to the JDBC
    specification but is not a recommended target type. Expected schema type was INTEGER.
  ✕ C04 gnp        NUMERIC  (numeric) NULL      →  Double
    … Reading a NULL value into Double will result in a runtime failure. Fix this by
    making the schema type NOT NULL or by changing the Scala type to Option[Double]
  ✕ C05 indepyear  SMALLINT (int2)    NULL      →
    Column is unused. Remove it from the SELECT statement.
  ```

  Limits the docs state: nullability "is a weak guarantee; columns introduced by an outer
  join might be nullable but JDBC will tend to report them as "might not be nullable"";
  "MySQL and MS-SQL do a particularly rotten job"; a query nobody lists is not checked,
  and one built from optional fragments is checked once per shape.
- **Effects.** The best typed of the family. `ConnectionIO[A]` describes work on one
  connection; `.transact(xa)` turns it into `IO[A]` and is the transaction. So "it's
  useful for your APIs to expose values in `ConnectionIO`, so higher-level code can place
  transaction boundaries as needed" (FAQ). Errors are not in the type: "exceptions are
  allowed to propagate". A unique clash becomes an `Either` only when asked.
- **Tests, compile time.** No test without a database. A third party measured compile
  time on 36,000 generated lines in 2023: doobie 26 s on Scala 2.13 against 9 s for
  Anorm, and 8 s on Scala 3 (the Typo author's post; old versions).

## 6. Skunk: SQL as text, checked by PostgreSQL each time it is prepared

Read: the docs site and source on main. v2.0.0-RC3 (6 Sep 2026); the site says "Skunk is
pre-release software!" PostgreSQL only, its own wire protocol, no JDBC. Same author as
doobie. Snippets adapted, not compiled.

```scala
val parcel: Codec[Parcel] = (int8 *: text *: int8.opt *: int4 *: timestamp).to[Parcel]
/*1*/ val byId: Query[Long, Parcel] =
        sql"SELECT id, tracking_code, courier_id, weight_grams, created_at FROM parcel WHERE id = $int8"
          .query(parcel)                           // s.prepare(byId).flatMap(_.option(42L))
/*3*/ sql"SELECT p.…, c.id, c.name FROM parcel p LEFT JOIN courier c ON c.id = p.courier_id"
        .query(parcel ~ courier.opt)               // Query[Void, (Parcel, Option[Courier])]
/*5*/ s.prepare(insertParcel).flatMap(_.execute((code, grams)))
        .recover { case SqlState.UniqueViolation(ex) => … ex.constraintName … }
/*6*/ s.transaction.use { _ => s.prepare(setWeight).flatMap(_.execute((g, id))) *>
                               s.prepare(addEvent).flatMap(_.execute((id, "reweighed"))) }
```

Tasks 2 and 4 are plain SQL in the same pattern.

- **Columns.** Codecs are explicit values that name the PostgreSQL type: `int4`, `text`,
  `int8.opt`. In the SQL, `$int8` is an *encoder*, not a value: "Postgres will expect an
  argument of type `varchar`"; the value comes at execution. So `Query[A, B]` states the
  argument type and the row type, and a `Fragment[A]`'s argument type is computed as
  fragments are combined. Decoders are by position: "it can become a maintenance issue
  when queries and their decoders become separated in code".
- **Against the real schema.** Automatic, at every prepare, with no test to write. The
  source line: `ColumnAlignmentException(query, td).raiseError[F, Unit].unlessA(
  query.isDynamic || query.decoder.types === td.types)` (`ParseDescribe.scala`, checked
  by me). Its message is "Asserted and actual column types differ", with a row per column
  (name, actual type, asserted type, "── type mismatch"), the statement's file and line,
  and a hint. It compares types, not nullability: a missing `.opt` is found when a null
  arrives. A statement never prepared is never checked; the docs suggest preparing when
  the service is built, which moves the check to start-up. I found no printed example of
  the message in the docs; the parts are quoted from the source that builds it.
- **Effects.** `Session[F]`, results in `F`. A transaction is a resource on the session
  with savepoints, and is *not* in the type: "all operations on that session during a
  transaction's lifespan will take part in the transaction. For this reason it is
  recommended that sessions not be used concurrently". After an error inside one, "The
  transaction must be rolled back to a savepoint to continue", so catching a unique
  clash needs a savepoint first.
- **A dependent type appears once.** `def insertExactly(ps: List[(String, Short)]):
  Command[ps.type]`: the command's type names the very list whose length shaped the SQL.
- **Tests.** Nothing without a PostgreSQL session.

## 7. Others that show a different idea

- **Magnum** (v2.0.0, 8 Nov 2026, Scala 3). An annotated case class, `@Table(…) case class
  User(@Id id: Long, …) derives DbCodec`, and repositories generated while compiling
  (`findById`, `insert`). Two ideas of its own. *Names from the type inside written SQL*:
  "When a column or table name changes you have to do a global find & replace. And if you
  miss a query, it's discovered at runtime", so `sql"SELECT ${u.firstName} FROM $u WHERE
  ${u.age} >= $minAge"`, where a renamed field stops compiling; the cost stated is that
  "these queries are harder to copy/paste into SQL editors". *Transactions as a required
  context*: "Annotate transactional methods with `using DbTx`, and ones that require
  connections with `using DbCon`. Since `DbTx <: DbCon`, it's impossible to call a method
  with the wrong context." No effect type; blocking.
- **Typr, formerly Typo** (last tagged release v0.31.0, Aug 2025; now a closed beta under
  a BSL licence, for Java, Kotlin and Scala). *The database is the source.* A generator
  reads the live schema and writes row types, a distinct id type per table that follows
  foreign keys (`parcel.courier_id` would be `Option[CourierId]`), repositories, mock
  repositories and a `TestInsert` that fills a row with random values. It also types
  hand-written `.sql` files: "your queries reside in their pure form". Its query language
  is small on purpose: "Neither aggregation nor projection is allowed — you always work on
  whole rows", and it "Works both when backed by in-memory stubs and by PostgreSQL", the
  only query language here that runs without a database. Its admitted limit: "nullability
  in columns returned by sql files and views is something which may never be _entirely_
  right".
- **sqala** (v0.9.2, 30 Nov 2026, Scala 3; README in Chinese, read in translation). Plain
  case classes, results as named tuples, and *SQL's own rules as type errors*: an
  aggregate in `WHERE`, a column beside an aggregate that is not grouped, nested
  aggregates. No other library here checks these; Quill says outright that it does not.
- **doobie-typesafe** (v0.5.1): typed column objects spliced into doobie's SQL strings, so
  the selected columns and the row type cannot disagree. Magnum's idea with types on the
  columns. **skunk-tables** (dormant since 2024) does the same for Skunk by macro.
- **Constraint types** (doobie-refined; Iron's doobie and Skunk modules): a type such as
  `String :| Not[Blank]` is checked again on every row read, at run time. Nothing ties it
  to the database's `CHECK` constraints.
- **TyQL** (research code; ECOOP 2026 paper, "Language-Integrated Recursive Queries", not
  read in full): named tuples and type-level matching instead of macros, and it rejects
  unsafe recursive queries while compiling.
- Also looked at, nothing new for this page: ScalikeJDBC (column names read from the live
  database at run time), Anorm and Relate (row parsers over SQL text), Squeryl, zio-sql
  (archived), ldbc (doobie and Skunk's ideas for MySQL), jOOQ (generated constants, Java).

## 8. What I could not verify

- **Compiled:** only ScalaSql's six tasks (on SQLite, not PostgreSQL). Every Slick, Quill,
  doobie, Skunk and Magnum snippet is an adaptation of a documented example. Least sure:
  Slick's join between a nullable and a non-null column; Quill's `count(e.id)` and
  `Ord.desc` on a time; Skunk's type for `count(*)`; Magnum's `Spec`.
- **Compile times:** nothing current and measured for Slick, ScalaSql or Skunk. Quill's
  and doobie's figures are users' and a third party's, on their own projects.
- **Retrospectives:** none found by Slick's authors (Zeiger, Vogt), by Quill's creator
  (Brasil), or for Skunk. Talks exist only as video and were not read. Ioffe's reasons
  for what ExoQuery changed are not written down anywhere I found.
- **Schema checks by absence:** that Slick and ScalaSql have no check against the real
  schema rests on finding none in their docs and source, not on a statement. That
  ProtoQuill has no probing rests on reading the code.
- **Through a summarising fetch, not raw text ("[summary]"):** the 2015 scalac.io post and
  2017 forum thread on Slick, the Quill-versus-Slick page as quoted in the Slick notes,
  and ScalikeJDBC's docs. None is quoted above except where marked.
- **Skunk's column-mismatch message:** quoted from the source that builds it, not from a
  run. What happens when a null meets a decoder without `.opt` was not confirmed.
- **Versions:** whether Quill 4.8.6 for Scala 2 reached Maven Central; which libraries
  Typr's 2026 beta targets (its docs site returned 404; the repository's copies were read).
- **Read by agents.** Four research agents read the sources and wrote notes with quotes
  and URLs; I read the notes in full and checked a dozen of the quotes above against the
  downloaded files myself (all matched). The rest are as the agents copied them.

## 9. Sources

All read 24 Dec 2026. The research notes are kept beside this page in
[typed-database-scala/](typed-database-scala/) (`notes-slick.md`, `notes-quill.md`,
`notes-scalasql.md` with the compiled program's output, `notes-others.md`). They give the
file and URL behind every quote, the example each snippet follows, and more than is used
here. The main places:

- **Slick:** <https://github.com/slick/slick> at `v3.6.1` and `main`: `doc/paradox/*.md`
  (rendered at <https://scala-slick.org/doc/3.6.1/>), `Shape.scala`, `Effect.scala`,
  `PostgresProfile.scala`; issues #489, #490, #497, #516, #1413, #3051, #3888; PRs #2696,
  #3542, #3795.
- **Quill:** <https://github.com/zio/zio-quill> at `master`, `docs/*.md` (rendered at
  <https://zio.dev/zio-quill/>); <https://github.com/zio/zio-protoquill> README; issues
  zio-quill #1353, #2040, #2737, #2807, #2881 and zio-protoquill #156, #619, #720, #783.
  Ioffe, <https://contributors.scala-lang.org/t/quill-dotty-update/4080> (26 Feb 2020).
  Cheney, Lindley, Wadler, "A Practical Theory of Language-Integrated Query", ICFP 2013,
  <https://homepages.inf.ed.ac.uk/slindley/papers/practical-theory-of-linq.pdf>. Najd,
  Lindley, Svenningsson, Wadler, "Everything Old Is New Again: Quoted Domain-Specific
  Languages", PEPM 2016, <https://homepages.inf.ed.ac.uk/wadler/papers/qdsl/qdsl.pdf>.
- **ScalaSql:** <https://github.com/com-lihaoyi/scalasql> at `0.3.2`: `readme.md`,
  `docs/{design,tutorial,cheatsheet,reference,developer}.md`, and the source; issues #4,
  #91, #92, #98, #99, #103. Li Haoyi's announcement, 15 Jan 2024,
  <https://www.lihaoyi.com/post/ScalaSqlaNewSQLDatabaseQueryLibraryforthecomlihaoyiScalaEcosystem.html>.
  Jamie Thompson on SimpleTable, 31 May 2025,
  <https://bishabosha.github.io/articles/scalasql-simpletable.html>.
- **doobie:** <https://typelevel.org/doobie/docs/> (chapters 4, 6 to 9, 12 to 15, 17);
  <https://github.com/typelevel/doobie>.
- **Skunk:** <https://typelevel.org/skunk/> (tutorials and reference);
  <https://github.com/typelevel/skunk> (`ParseDescribe.scala`, the `exception` package).
- **Others:** <https://github.com/AugustNagro/magnum>; <https://github.com/typr-dev/typr>
  (`site/docs-typr/`, and its 2023 post on compile times); <https://github.com/wz7982/sqala>;
  <https://arturaz.github.io/doobie-typesafe/>; <https://github.com/Iltotore/iron>;
  <https://github.com/aherlihy/tyql> and <https://arxiv.org/abs/2504.02443>.
