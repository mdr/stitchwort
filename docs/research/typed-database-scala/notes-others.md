# Notes: doobie, Skunk and other Scala database libraries

All pages read on 24 Dec 2026. Every snippet marked **(adapted)** is my adaptation of the
cited docs example to the courier/parcel/event schema and was **not compiled**. Text in
"quotes" is copied from the page named. HTML pages were fetched and stripped to text; markdown
and Scala sources were fetched raw from GitHub.

Schema used: `courier(id, name)`, `parcel(id, tracking_code UNIQUE, courier_id NULL FK,
weight_grams, created_at)`, `event(id, parcel_id FK, kind, at)`.

---

## 1. doobie

- Repo https://github.com/typelevel/doobie ; docs https://typelevel.org/doobie/docs/ ("Book of Doobie").
- Latest release: **v1.0.0-RC14, 15 Nov 2026** (https://github.com/typelevel/doobie/releases/tag/v1.0.0-RC14);
  its notes say "This release will be the last before 1.0.0 (unless critical bug fixes are needed)".
  RC13 12 Jun 2026, RC12 5 Mar 2026. Last push to the repo 20 Dec 2026.
- Scala versions in `build.sbt` on main: `scala212Version = "2.12.21"`, `scala213Version = "2.13.18"`,
  `scala3Version = "3.3.9"` (https://raw.githubusercontent.com/typelevel/doobie/main/build.sbt). So Scala 3: yes.
- The current docs import `org.typelevel.doobie._` and `org.typelevel.doobie.implicits._` (every docs page);
  older material uses `doobie._`. NOT VERIFIED: in which release the package moved.
- One-line description (docs intro source,
  https://raw.githubusercontent.com/typelevel/doobie/main/modules/docs/src/main/mdoc/docs/01-Introduction.md):
  "a pure-functional JDBC layer for Scala".

### Six tasks (all adapted, not compiled)

Common:

```scala
import org.typelevel.doobie._
import org.typelevel.doobie.implicits._
import org.typelevel.doobie.postgres._            // sqlstate constants
import org.typelevel.doobie.postgres.implicits._  // java.time mappings (FAQ)
import cats.syntax.all._
import java.time.LocalDateTime

case class Courier(id: Long, name: String)
case class Parcel(id: Long, trackingCode: String, courierId: Option[Long],
                  weightGrams: Int, createdAt: LocalDateTime)
```

1. Row by id. Based on "Selecting Data" (https://typelevel.org/doobie/docs/04-Selecting.html), whose
   original is `sql"select code, name, population, gnp from country".query[Country]`, and its list of
   result methods: "`.unique` which returns a single value, raising an exception if there is not exactly
   one row returned", "`.option` which returns an Option, raising an exception if there is more than one
   row returned".

```scala
def parcelById(id: Long): ConnectionIO[Option[Parcel]] =
  sql"""select id, tracking_code, courier_id, weight_grams, created_at
        from parcel where id = $id""".query[Parcel].option
```

2. Filtered, ordered, limited. Based on the Fragments chapter
   (https://typelevel.org/doobie/docs/08-Fragments.html): original
   `fr"SELECT name, code, population FROM country" ++ whereAndOpt(f1, f2, f3) ++ fr"LIMIT $limit"`.

```scala
import Fragments.whereAndOpt
def parcels(minWeight: Option[Int], courier: Option[Long], limit: Long): Query0[Parcel] = {
  val f1 = minWeight.map(w => fr"weight_grams >= $w")
  val f2 = courier.map(c => fr"courier_id = $c")
  (fr"select id, tracking_code, courier_id, weight_grams, created_at from parcel" ++
     whereAndOpt(f1, f2) ++ fr"order by created_at desc" ++ fr"limit $limit").query[Parcel]
}
```

3. Joins. Based on the FAQ "How do I handle outer joins?" (https://typelevel.org/doobie/docs/17-FAQ.html):
   "With an outer join you end up with set of nullable columns, which you typically want to map to a
   single Option of some composite type, which doobie can do for you. If all columns are null you will
   get back None." The docs' query ends `.query[(Country, Option[City2])]`.

```scala
// inner: the row type has no Option
val inner: Query0[(Parcel, Courier)] =
  sql"""select p.id, p.tracking_code, p.courier_id, p.weight_grams, p.created_at, c.id, c.name
        from parcel p join courier c on c.id = p.courier_id""".query[(Parcel, Courier)]
// left: the programmer writes Option[Courier]; nothing in the compiler forces it
val left: Query0[(Parcel, Option[Courier])] =
  sql"""select p.id, p.tracking_code, p.courier_id, p.weight_grams, p.created_at, c.id, c.name
        from parcel p left join courier c on c.id = p.courier_id""".query[(Parcel, Option[Courier])]
```

   The nullable side's type is whatever is written in `.query[...]`; the SQL is an opaque string. The
   mappings chapter (https://typelevel.org/doobie/docs/12-Custom-Mappings.html) gives the rule:
   "doobie provides `Read[Option[A]]` and `Write[Option[A]]` ... mapping all columns to nullable schema
   types. This allows you to map the columns from an `OUTER JOIN` to an optional data type."

4. Group by: plain SQL, row type a tuple (same pattern as task 1; no docs example of GROUP BY found).

```scala
val eventsPerParcel: Query0[(Long, Long)] =
  sql"select parcel_id, count(*) from event group by parcel_id".query[(Long, Long)]
```

5. Insert that may clash. Based on "Error Handling" (https://typelevel.org/doobie/docs/09-Error-Handling.html).
   The docs' original:

```scala
def safeInsert(s: String): ConnectionIO[Either[String, Person]] =
  insert(s).attemptSomeSqlState {
    case sqlstate.class23.UNIQUE_VIOLATION => "Oops!"
  }
```

   and the raw failure they show: `ERROR: duplicate key value violates unique constraint "person_name_key"`
   / `Detail: Key (name)=(bob) already exists.` / `23505`. Adapted:

```scala
def insertParcel(code: String, grams: Int): ConnectionIO[Either[String, Long]] =
  sql"insert into parcel (tracking_code, weight_grams, created_at) values ($code, $grams, now())"
    .update.withUniqueGeneratedKeys[Long]("id")
    .attemptSomeSqlState { case sqlstate.class23.UNIQUE_VIOLATION => s"duplicate $code" }
```

   So: an exception (`java.sql.SQLException` with SQLSTATE 23505) by default; an `Either` only if asked for.
   `ON CONFLICT` is just SQL text you write. The Postgres module adds named handlers: "Recovery
   combinators for each of these states (`onUniqueViolation` for example) are provided in
   `doobie.postgres.syntax`" (https://typelevel.org/doobie/docs/15-Extensions-PostgreSQL.html); source:
   `def onUniqueViolation(handler: => M[A]): M[A] = exceptSomeSqlState(ma) { case class23.UNIQUE_VIOLATION => handler }`
   (https://raw.githubusercontent.com/typelevel/doobie/main/modules/postgres/src/main/scala/doobie/postgres/syntax/syntax.scala).
   Other combinators listed in the chapter: `attemptSql`, `attemptSomeSql`, `exceptSql`, `onSqlException`,
   `attemptSqlState`, `attemptSomeSqlState`, `exceptSqlState`, `exceptSomeSqlState`.
   NOT VERIFIED: whether a caught unique violation inside a Postgres transaction needs a savepoint in
   doobie (Skunk's docs say so for Postgres; doobie's chapter does not mention it).

6. Partial update plus insert in one transaction. Based on the FAQ "How do I do several things in the
   same transaction?": "You can use a `for` comprehension to compose any number of `ConnectionIO` programs,
   and then call `.transact(xa)` on the result. All of the composed programs will run in the same
   transaction."

```scala
def reweigh(parcelId: Long, grams: Int): ConnectionIO[Unit] =
  for {
    _ <- sql"update parcel set weight_grams = $grams where id = $parcelId".update.run
    _ <- sql"insert into event (parcel_id, kind, at) values ($parcelId, 'reweighed', now())".update.run
  } yield ()
// reweigh(1, 900).transact(xa) : IO[Unit]
```

### Questions

a. **Table declaration.** None. There is no table object; a case class per row shape and the column list
   in each SQL string. Column names and their order are repeated in every query; the case class fields
   are matched **by position**, not by name (the docs' `Country(code, name, pop, gnp)` reads a column
   called `population`).

b. **Column to typed value.** Plain SQL string plus typeclasses. "`Get[A]` describes a mapping from some
   non-nullable schema type to Scala type `A`, and from the equivalent nullable schema type to
   `Option[A]`" and "`Put[A]` describes a mapping from Scala type `A` to some non-nullable schema type"
   (12-Custom-Mappings). Rows: `Read`/`Write`, derived: "We can `Read` or `Write` a product type (case
   class or tuple) if its shapeless `Generic` representation (i.e., its fields as an `HList`) can be read
   or written". Interpolated `$x` values become `?` parameters (the Fragments chapter shows
   `Fragment("where code = ? ")`).

c. **Query type and composition.** `Fragment` (SQL text + parameters) composes by `++` or by
   interpolating one fragment in another: "You can also use Fragments in `fr` interpolator directly."
   `Fragment.const` splices raw text: "Note that `Fragment.const` performs no escaping of passed strings.
   Passing user-supplied data is an injection risk." `.query[A]` gives `Query0[A]`, `.update` gives
   `Update0`; `Query[A, B]`/`Update[A]` are the forms with unapplied parameters ("`sql"... $a $b ..."`
   ... is syntactic sugar for ... `Update[(Int, String)]("... ? ? ...").run((a, b))`, 07-Updating).
   A reusable filter is a function returning a `Fragment` (`def whereCode(s: String) = fr"where code = $s"`).
   Composition is textual: a fragment carries no column or row type, so nothing checks that a filter
   fragment mentions columns the surrounding query has.

d. **NULL.** Only at the edges. A nullable column is read as `Option`; SQL three-valued logic stays inside
   the SQL string. Reading NULL into a non-Option type fails at run time: the exception is
   `NonNullableColumnRead`, "SQL `NULL` read at column $index (JDBC type $jdbcType) but mapping is to a
   non-Option type; use Option here." (https://raw.githubusercontent.com/typelevel/doobie/main/modules/core/src/main/scala/doobie/util/invariant.scala).
   The error chapter: "doobie will raise an `InvariantViolation` in response to invalid type mappings,
   unknown JDBC constants returned by drivers, observed `NULL` values, and other violations of invariants
   that doobie assumes. These exceptions indicate programmer error or driver non-compliance and are
   generally unrecoverable."

e. **What is unchecked, and the schema check.** The compiler checks only that every interpolated value
   has a `Put` and the row type a `Read`. SQL syntax, table and column names, column count, column types
   and nullability are unchecked until the statement runs, or until the **query check** runs
   (https://typelevel.org/doobie/docs/06-Checking.html, https://typelevel.org/doobie/docs/13-Unit-Testing.html):
   - How: "a `Query` value has enough type information to describe all parameter and column mappings,
     as well as the SQL literal itself (with interpolated parameters erased into `?`). From here it is
     straightforward to prepare the statement, pull the `ResultsetMetaData` and `DatabaseMetaData` and
     work out whether things are aligned correctly".
   - Needs a live database: "The `check` logic requires both a database connection and concrete `Get` and
     `Put` instances".
   - What it reports: "SQL validity. The query must compile, which means it must be consistent with the
     schema."; "Parameter and column arity."; "Nullability. A parameter or column that is provably
     nullable must be mapped to a Scala `Option`. Note that this is a weak guarantee; columns introduced by
     an outer join might be nullable but JDBC will tend to report them as "might not be nullable" which
     isn't useful information."; "Coercibility of types. ... doobie encodes the JDBC spec and combines this
     with vendor-specific metadata to determine whether a given asserted mapping is sensible or not, and if
     not, will suggest a fix".
   - Where: "doobie supports `check` for queries and updates in four ways: programmatically, via YOLO mode
     in the REPL, and via the `doobie-specs2`, `doobie-scalatest` and `doobie-munit` packages" (a
     `doobie-weaver` checker is also documented).
   - Limits: "we can only check values of type `Query0` and `Update0`; we can't check `Process` or
     `ConnectionIO` values, so a good practice is to define your queries in a DAO module"; "query arguments
     are never used, so they can be any values that typecheck"; drivers: "MySQL and MS-SQL do a
     particularly rotten job in this department", workaround `checkOutput`.
   - Each query must be listed in a test by hand (`check(trivial)`, `checkOutput(biggerThan(0))`); a query
     nobody lists is not checked. A query built from optional fragments is checked once per shape you call
     it with (the Fragments chapter checks `select(None, None, Nil, 10)`, then one filter, then three).
   - Docs' scalatest output, verbatim (13-Unit-Testing), for
     `case class Country(code: Int, name: String, pop: Int, gnp: Double)` and
     `select code, name, population, gnp, indepyear from country where population > $minPop`:

```
// - biggerThan *** FAILED ***
//   Query0[MdocApp.this.Country] defined at 13-Unit-Testing.md:57
//     select code, name, population, gnp, indepyear
//     from country
//     where population > ?
//     ✓ SQL Compiles and TypeChecks
//     ✕ C01 code       CHAR     (bpchar)  NOT NULL  →  Int
//       CHAR (bpchar) is ostensibly coercible to Int according to the JDBC
//       specification but is not a recommended target type. Expected
//       schema type was INTEGER.
//     ✓ C02 name       VARCHAR  (varchar) NOT NULL  →  String
//     ✓ C03 population INTEGER  (int4)    NOT NULL  →  Int
//     ✕ C04 gnp        NUMERIC  (numeric) NULL      →  Double
//       NUMERIC (numeric) is ostensibly coercible to Double according to
//       the JDBC specification but is not a recommended target type.
//       Expected schema type was FLOAT or DOUBLE.
//       Reading a NULL value into Double will result in a runtime failure.
//       Fix this by making the schema type NOT NULL or by changing the
//       Scala type to Option[Double]
//     ✕ C05 indepyear  SMALLINT (int2)    NULL      →  
//       Column is unused. Remove it from the SELECT statement. (Checker.scala:72)
// - update *** FAILED ***
//   Update0 defined at 13-Unit-Testing.md:65
//     update country set name = "new" where name = "old"
//     ✕ SQL Compiles and TypeChecks
//       ERROR: column "old" does not exist
//        Position: 51 (Checker.scala:72)
```

     Note what the report holds: source position of the query, the SQL with `?`, one line per column
     with JDBC type, vendor type, nullability and the Scala type, and a suggested fix in words.
     (In this run the query was checked with `checkOutput`, so the `Short` parameter is not reported; the
     Checking chapter lists the full `check` result in prose: "a parameter coercion that should always
     work but is not required to be supported by compliant drivers; two column coercions that are
     supported by JDBC but are not recommended and can fail in some cases; a column nullability mismatch,
     where a column that is provably nullable is read into a non-Option type; and an unused column.")

f. **Generated SQL.** None generated: the SQL is the programmer's text with `?` for parameters. The only
   machine-made parts are the `Fragments` helpers (`in`, `whereAndOpt`), e.g. docs output
   `Fragment("IN (?, ?, ?) ")`.

g. **Dropping to hand-written SQL.** It is all hand-written SQL; there is no higher level to drop from.
   Below it sits the JDBC-level API: "The `sql` interpolator is sugar for constructors defined in the
   `doobie.hi.connection` module" (04-Selecting, "Diving Deeper").

h. **Testing without a database.** Not offered by the checker: it needs a connection (quote in e). The
   docs test against a local Postgres `world` database. NOT VERIFIED: any official in-memory stub.

i. **Transactions and effects in types.** `ConnectionIO[A]` (a free monad over JDBC connection
   operations) is a description; `.transact(xa)` with a `Transactor[M]` turns it into `M[A]`
   ("`sql"select name from country".query[String].to[List]` // `ConnectionIO[List[String]]` ...
   `.transact(xa)` // `IO[List[String]]`). The transaction boundary is where `transact` is called:
   "it's useful for your APIs to expose values in `ConnectionIO`, so higher-level code can place
   transaction boundaries as needed" (FAQ). A `Transactor` holds "a source of connections", "an
   interpreter from `ConnectionOp ~> M`" and "a transaction `Strategy`" (14-Managing-Connections).
   Errors are not in the type: "doobie adopts the second strategy: exceptions are allowed to propagate
   and escape unless handled explicitly (exactly as `IO` works)" (09-Error-Handling).

j. **Error messages and compile times.**
   - The checker report above is the main diagnostic; it appears at test time, not compile time.
   - Scala 3 derivation limit, in the docs' own FAQ: "You will hit the the default Scala 3 compiler
     inline limit if you're deriving instances for large case classes (~30+). You can increase this limit
     with the `-Xmax-inlines` setting."
   - Compile time, measured by Typo's author on about 36,000 lines of generated repository code
     (https://github.com/typr-dev/typr/blob/main/site/blog/2023-12-17-the-cost-of-implicits.mdx, Dec 2023;
     average ms): doobie 23,452 (Scala 2.12), 26,086 (2.13), 7,862 (3); anorm 9,912 / 8,900 / 7,645;
     zio-jdbc 9,484 / 10,094 / 8,954; baseline case classes only 2,346 / 4,273 / 4,319. His reading:
     "doobie takes more than double the time to compile compared to anorm and zio-jdbc for Scala 2.x."
     This is a 2023 measurement by a third party, of older versions.

k. **Retrospectives.**
   - The docs concede the check is weak on outer joins and on some drivers (quotes in e).
   - The same author's later library, Skunk, drops JDBC altogether (section 2); the Checking chapter
     calls the JDBC type-mapping specification "quite terrible".
   - NOT VERIFIED: an explicit statement by doobie's authors on why checking is at test time rather than
     compile time. (A search result attributed to old doobie docs the words "it's potentially hairy to
     implement. So for now checking happens at unit-test time", but I could not find them on the 0.2.0,
     0.2.3 or 0.3.0 Checking pages.)

---

## 2. Skunk

- Repo https://github.com/typelevel/skunk ; docs https://typelevel.org/skunk/ .
- Latest release: **v2.0.0-RC3, 6 Sep 2026** (pre-release; https://github.com/typelevel/skunk/releases/tag/v2.0.0-RC3);
  RC1/RC2 14 Jul 2026. Last push 21 Dec 2026. The docs site's install line still says
  `"org.tpolecat" %% "skunk-core" % "0.6.5"`, and the site states "Skunk is pre-release software! Code and
  documentation are under active development!" and "Skunk is published for Scala 2.12, 2.13, and 3 on JVM,
  Node.js, and Native." `build.sbt` on main: `crossScalaVersions := Seq(`scala-2.13`, `scala-3.0`)`.
- What it is (site overview): "Skunk is a Postgres library for Scala."; "Skunk is powered by cats,
  cats-effect, scodec, and fs2."; "Skunk is purely functional, non-blocking, and provides a tagless-final
  API."; "Skunk gives very good error messages." No JDBC: a session "is ultimately a TCP Socket"
  (https://typelevel.org/skunk/reference/Sessions.html), and it uses Postgres's own simple and extended
  query protocols (Query tutorial).

### Six tasks (all adapted, not compiled)

```scala
import skunk._
import skunk.implicits._
import skunk.codec.all._
import cats.effect.IO
import cats.syntax.all._
import java.time.LocalDateTime

case class Courier(id: Long, name: String)
case class Parcel(id: Long, trackingCode: String, courierId: Option[Long],
                  weightGrams: Int, createdAt: LocalDateTime)
val courier: Codec[Courier] = (int8 *: text).to[Courier]
val parcel: Codec[Parcel]   = (int8 *: text *: int8.opt *: int4 *: timestamp).to[Parcel]
```

   (`int8` → `Long`, `text` → `String`, `timestamp` → `java.time.LocalDateTime`: Schema Types reference,
   https://typelevel.org/skunk/reference/SchemaTypes.html.)

1. Row by id. Based on the Query tutorial (https://typelevel.org/skunk/tutorial/Query.html); original:

```scala
val e: Query[String, Country] =
  sql"""
    SELECT name, population
    FROM   country
    WHERE  name LIKE $varchar
  """.query(country)
```

```scala
val parcelById: Query[Long, Parcel] =
  sql"""SELECT id, tracking_code, courier_id, weight_grams, created_at
        FROM parcel WHERE id = $int8""".query(parcel)
// s.prepare(parcelById).flatMap(_.option(42L)) : IO[Option[Parcel]]
```

   Note `$int8` in the SQL is an **encoder**, not a value: "we have interpolated a value called `varchar`,
   which has type `Encoder[String]`. This means that Postgres will expect an argument of type `varchar`".
   The value arrives later, at `option(42L)`.

2. Filtered, ordered, limited. Based on the tutorial's multi-parameter query
   (`WHERE name LIKE $varchar AND population < $int4`, type `Query[String *: Int *: EmptyTuple, Country]`).

```scala
val heavy: Query[Int *: Int *: EmptyTuple, Parcel] =
  sql"""SELECT id, tracking_code, courier_id, weight_grams, created_at FROM parcel
        WHERE weight_grams >= $int4 ORDER BY created_at DESC LIMIT $int4""".query(parcel)
```

   For optional filters, the Fragments reference (https://typelevel.org/skunk/reference/Fragments.html)
   uses `AppliedFragment`: its example builds `conds.foldSmash(void" WHERE ", void" AND ", AppliedFragment.empty)`
   and prints `"SELECT code FROM country WHERE name LIKE $1 AND population > $2"`.

3. Joins. Based on the repo's example
   https://github.com/typelevel/skunk/blob/main/modules/example/src/main/scala/Join.scala , whose query has
   type `Query[Pattern, ((String, String, Int), Option[City])]` and decoder
   `(varchar *: bpchar(3) *: int4).to[(String, String, Int)] ~ (varchar *: int4).to[City].opt`.

```scala
val inner: Query[Void, (Parcel, Courier)] =
  sql"""SELECT p.id, p.tracking_code, p.courier_id, p.weight_grams, p.created_at, c.id, c.name
        FROM parcel p JOIN courier c ON c.id = p.courier_id""".query(parcel ~ courier)
val left: Query[Void, (Parcel, Option[Courier])] =
  sql"""SELECT p.id, p.tracking_code, p.courier_id, p.weight_grams, p.created_at, c.id, c.name
        FROM parcel p LEFT JOIN courier c ON c.id = p.courier_id""".query(parcel ~ courier.opt)
```

   The nullable side is `Option[Courier]` because the programmer wrote `.opt` on the codec.

4. Group by (plain SQL; the decoder must name the Postgres type of `count(*)`, which I took to be `int8`: NOT VERIFIED here):

```scala
val eventsPerParcel: Query[Void, (Long, Long)] =
  sql"SELECT parcel_id, count(*) FROM event GROUP BY parcel_id".query(int8 ~ int8)
```

5. Insert that may clash. Based on the Transactions tutorial's full example
   (https://typelevel.org/skunk/tutorial/Transactions.html); original:

```scala
sp <- xa.savepoint
_  <- pc.execute(p).recoverWith {
        case SqlState.UniqueViolation(ex) =>
         IO.println(s"Unique violation: ${ex.constraintName.getOrElse("<unknown>")}, rolling back...") *>
          xa.rollback(sp)
      }
```

   with the docs' comment "Note that a bulk insert with an ON CONFLICT clause would be much more
   efficient, this is just for demonstration." Adapted:

```scala
val insertParcel: Command[String *: Int *: EmptyTuple] =
  sql"INSERT INTO parcel (tracking_code, weight_grams, created_at) VALUES ($text, $int4, now())".command
def tryInsert(s: Session[IO], code: String, grams: Int): IO[Either[String, Unit]] =
  s.prepare(insertParcel).flatMap(_.execute((code, grams))).as(().asRight[String]).recover {
    case SqlState.UniqueViolation(ex) => s"duplicate: ${ex.constraintName.getOrElse("?")}".asLeft
  }
```

   So: a raised exception (`PostgresErrorException`) matched with the `SqlState.UniqueViolation`
   extractor, which exposes the constraint name. Inside a transaction the error puts the session in
   Postgres's failed state: "Error — An error has occurred. The transaction must be rolled back to a
   savepoint to continue; or must be rolled back entirely to terminate." `ON CONFLICT` is SQL you write.

6. Partial update plus insert in one transaction. Based on "Basic Usage Pattern":
   `s.transaction.use { xa => // transactional action here }`.

```scala
val setWeight: Command[Int *: Long *: EmptyTuple] =
  sql"UPDATE parcel SET weight_grams = $int4 WHERE id = $int8".command
val addEvent: Command[Long *: String *: EmptyTuple] =
  sql"INSERT INTO event (parcel_id, kind, at) VALUES ($int8, $text, now())".command
def reweigh(s: Session[IO], id: Long, grams: Int): IO[Unit] =
  s.transaction.use { _ =>
    s.prepare(setWeight).flatMap(_.execute((grams, id))) *>
    s.prepare(addEvent).flatMap(_.execute((id, "reweighed"))).void
  }
```

### Questions

a. **Table declaration.** None, as in doobie. A case class and a codec per row shape
   (`(varchar *: bpchar(3) *: int4).to[Country]`), plus the column list in each SQL string. The Postgres
   type of each column is written again in every codec; that repetition is what Skunk checks (e).

b. **Column to typed value.** Plain SQL string with **explicit codecs as values**, no implicit lookup:
   "The argument to `query` is a value called `varchar`, which has type `Decoder[String]` and defines the
   read relationship between the Postgres type `varchar` and the Scala type `String`." "`varchar`
   actually has type `Codec[String]`, which extends both `Encoder[String]` and `Decoder[String]`." Codecs
   compose with `*:` / `~` into "twiddle lists" and map to case classes with `.to[Country]`
   (https://typelevel.org/skunk/reference/TwiddleLists.html: "On Scala 3, `*:` and `EmptyTuple` come from
   the standard library and are exactly the same as a n-argument tuple"; on Scala 2 they are aliases for
   Shapeless HLists). Decoders are positional: "Because decoders are structural (i.e., they rely only on
   the position of column values) it can become a maintenance issue when queries and their decoders
   become separated in code. Try to keep decoders close to the queries that use them."

c. **Query type and composition.** `Fragment[A]` (A = argument type), `Query[A, B]` (arguments A, rows
   B), `Command[A]`; `Void` for no parameters. The docs print the value:
   `Query(sql = "SELECT name FROM country", origin = Origin(file = "Query.md", line = 30), encoder = Codec(void), decoder = Codec(varchar), isDynamic = false)`
   so a query knows its source file and line. Fragments compose by product or interpolation, and the
   argument type is computed: `sql"SELECT $int4, foo FROM blah WHERE $f7 AND x = $int2"` has type
   `Fragment[Int *: String *: Short *: EmptyTuple]`; "Note how the output type is computed, and parameters
   are renumbered as necessary." `Query.map`, `Command.contramap`, `.to[CaseClass]` adapt the types.
   Dynamic statements use `AppliedFragment`: "forms a monoid, with an opaque argument of an existential
   argument type". Raw text: `#$table`, with "Interpolating a literal string into a `Fragment` is a SQL
   injection risk." As in doobie, a fragment has no row or column type, so composition is textual.
   A dependent type is used for list arguments: `def insertExactly(ps: List[(String, Short)]): Command[ps.type]`,
   so passing another list is "error: type mismatch; found: List[(String, Short)] required: ...pairs.type"
   (https://typelevel.org/skunk/tutorial/Command.html).

d. **NULL.** At the edges only: "You need to add `.opt` to encoders/decoders (`int4.opt` for example) to
   indicate nullability. Keep in mind that for interpolated encoders you'll need to write `${int4.opt}`."
   (Query tutorial, "Experiment"). The prepare-time check in (e) compares **types only**: the source line
   is `query.decoder.types === td.types`, with no nullability in it, so a missing `.opt` is found only
   when a NULL arrives (a `DecodeException` exists in the exception package; NOT VERIFIED: its exact
   message). Schema Types also notes: "Skunk does not yet support arrays containing nullable elements.
   Attempting to decode such a value will provoke a runtime failure."

e. **What is unchecked; the schema check.** The compiler checks that the Scala argument and row types
   agree with the codecs ("specifying a type ensures that the chosen encoders and decoders are consistent
   with the expected input and output Scala types"). SQL text, names, and the codec-versus-column match
   are not known to the compiler. But Skunk checks them **every time a statement is prepared**, against
   what Postgres itself reports, with no separate test needed:
   - Source, `ParseDescribe.scala` line 158
     (https://raw.githubusercontent.com/typelevel/skunk/main/modules/core/shared/src/main/scala/net/protocol/ParseDescribe.scala):
     `ColumnAlignmentException(query, td).raiseError[F, Unit].unlessA(query.isDynamic || query.decoder.types === td.types)`.
     The same file raises `UnknownOidException`, `UnknownTypeException`, `TooManyParametersException`,
     `NoDataException`, `UnexpectedRowsException`. Parameter types go to Postgres as the encoders' type
     oids (`stmt.encoder.oids(ty)`), so Postgres rejects a parameter of the wrong type itself.
   - The exception's fixed text
     (https://raw.githubusercontent.com/typelevel/skunk/main/modules/core/shared/src/main/scala/exception/ColumnAlignmentException.scala):
     message "Asserted and actual column types differ."; hint "The decoder you provided is incompatible
     with the output columns for this query. You may need to add or remove columns from the query or your
     decoder, change their types, or add explicit SQL casts."; then a section "The actual and asserted
     output columns are" with one grid row per column: name, actual type, `->`, asserted type, and a mark
     "── type mismatch", "── unmapped column" or "── missing column".
   - The general layout from `SkunkException.scala` (same folder): a title "Skunk encountered a problem
     related to use of <method>\n  at <file:line>", then "  Problem: ", "   Detail: ", "     Hint: ",
     then "The statement under consideration was defined\n  at <file:line>" followed by the SQL with the
     error position marked, then "and the arguments were provided\n  at <file:line>" with each argument's
     number, type and value; every line is prefixed "🔥  ".
   - **NOT FOUND in the current docs: a printed example of the column-mismatch message.** The tutorial
     only invites the reader to provoke it (Setup: "Change the decoder from `date` to another type like
     `timestamp`"; Query: "Which kinds of errors are detected at compile-time vs. runtime?"). The repo's
     `modules/example/src/main/scala/Error.scala` provokes a different error (a misspelt column
     `popsulation`). The text above is quoted from the source that builds the message, not from output.
   - So the check is at run time but early (when the statement is prepared, before any row), needs no
     test to be written, and covers every statement actually prepared. A statement never prepared in a
     run is never checked. The docs suggest preparing at service construction ("we are preparing the query
     on construction, so our service can run it many times without paying the planning cost again"), which
     moves the check to start-up.

f. **Generated SQL.** None; the programmer's text with `$1, $2` placeholders
   (`sql = "SELECT name, population FROM country WHERE name LIKE $1 AND population < $2"`). Encoder
   combinators generate placeholder lists only: `sql"INSERT ... VALUES ${(int4 *: varchar).values.list(3)}".sql`
   gives `"INSERT ... VALUES ($1, $2), ($3, $4), ($5, $6)"`. "Skunk never interpolates statement arguments."

g. **Dropping to hand-written SQL.** It already is. Nothing lower is documented for users.

h. **Testing without a database.** NOT VERIFIED; nothing in the docs. Everything, including the check,
   needs a Postgres session.

i. **Transactions and effects in types.** Tagless final: `Session[F]`, results in `F[...]` or
   `Stream[F, ...]`; sessions and prepared statements are `Resource`s. A transaction is a resource on the
   session: "If the action completes normally, the transaction will be committed. If the action is
   cancelled (via `Fiber.cancel`) the transaction will be rolled back. If the action raises an exception,
   the transaction will be rolled back and the exception will be re-raised." The handle `xa` offers
   `xa.savepoint`, `xa.rollback(sp)`, `xa.commit`, `xa.status`. Being in a transaction is **not** in the
   type: "Because transaction status is a property of the session itself, all operations on that session
   during a transaction's lifespan will take part in the transaction. For this reason it is recommended
   that sessions not be used concurrently in the presence of transactions." Compare doobie, where
   `ConnectionIO` marks what must run on one connection.

j. **Error messages and compile times.** The design goal is stated on the home page ("Skunk gives very
   good error messages") and implemented as in (e): source positions of the statement and its arguments,
   the SQL with the position marked, argument values, a hint. Compile-time type errors are ordinary Scala
   ones; a real example from a user
   (https://users.scala-lang.org/t/skunk-type-mismatch/9432, Jul 2023): "found: skunk.Query[String *: Int
   *: org.typelevel.twiddles.EmptyTuple,br.com.ValueObject] ... required: skunk.Query[String *: Int,
   br.com.ValueObject]" — the twiddle-list types leak into messages. NOT VERIFIED: compile-time benchmarks.

k. **Retrospectives.** NOT VERIFIED: I found no written retrospective. The home page links the author's
   talk on its architecture (Scala Days 2019, https://www.youtube.com/watch?v=NJrgj1vQeAI), not read. The
   docs themselves have "TBD" sections (Sessions: "TBD - talk about pooling, session lifecycle, cleanup,
   etc."). Third-party wrappers exist because of the repetition in (a): see skunk-tables below.

### doobie and Skunk side by side

| | doobie | Skunk |
|---|---|---|
| Transport | JDBC, any database | Postgres wire protocol only |
| Column types | implicit `Get`/`Put`/`Read`/`Write` chosen by Scala type | explicit codec values naming the Postgres type (`int4`, `varchar`) |
| Parameters | values interpolated (`$minPop`) | encoders interpolated (`$int4`), values passed at execution |
| Schema check | a test you write per query (`check(q)`), reports types **and** nullability, with fixes | automatic at every prepare, types only |
| Transaction in types | yes: `ConnectionIO` then `.transact(xa)` | no: a resource on a shared `Session[F]` |
| Unique violation | `SQLException`, SQLSTATE combinators (`attemptSomeSqlState`, `onUniqueViolation`) | `SqlState.UniqueViolation(ex)` extractor, savepoints |

---

## 3. Other libraries

### Magnum — SQL strings whose column names come from the case class

- https://github.com/AugustNagro/magnum ; README read at master. **v2.0.0, 8 Nov 2026** (M4 5 Oct 2026).
  "Magnum requires Scala >= 3.9.0" (Scala 3 only). JDBC, "No dependencies".
- Table = an annotated case class (README):

```scala
@Table(PostgresDbType, SqlNameMapper.CamelToSnakeCase)
case class User(
  @Id id: Long,
  firstName: Option[String],
  lastName: String,
  created: OffsetDateTime
) derives DbCodec

val userRepo = Repo[UserCreator, User, Long]
```

  "The `ImmutableRepo` class auto-generates the following methods at compile-time" (`count`, `existsById`,
  `findAll`, `findById`, ...); `Repo` adds `insert`, `insertReturning`, `update`, `delete`... . Three type
  parameters because of generated columns: "The first defines the Entity-Creator, which should omit any
  fields that are auto-generated. ... This is verified at compile time."
- **The distinct idea: `TableInfo`, "future-proof queries".** "A common problem when writing SQL queries
  is that they're difficult to refactor. When a column or table name changes you have to do a global find &
  replace. And if you miss a query, it's discovered at runtime." So names are interpolated from the class:

```scala
val u: TableInfo[UserCreator, User, Long] = repo.table
// equiv to SELECT DISTINCT first_name FROM user WHERE age > = ?
sql"""
   SELECT DISTINCT ${u.firstName} FROM $u
   WHERE ${u.age} >= $minAge
   """.query[String].run()
```

  and joins use aliases: `val c = TableInfo[Car, Car, Null].alias("c")` ...
  `JOIN $p ON ${p.id} = ${c.personId}`. The stated cost: "these queries are harder to copy/paste into SQL
  editors". Renaming a field breaks the query at compile time; the SQL's shape and the result type
  (`.query[String]`) are still unchecked.
- Tasks (adapted, not compiled):

```scala
@Table(PostgresDbType, SqlNameMapper.CamelToSnakeCase)
case class Parcel(@Id id: Long, trackingCode: String, courierId: Option[Long],
                  weightGrams: Int, createdAt: OffsetDateTime) derives DbCodec
val parcels = Repo[ParcelCreator, Parcel, Long]
// 1. by id
xa.connect { parcels.findById(42L) }                       // Option[Parcel]
// 2. filtered, ordered, limited: Spec (README: Spec[User].where(sql"...").seek(...).limit(10))
val spec = Spec[Parcel].where(sql"weight_grams >= $min").orderBy("created_at", SortOrder.Desc).limit(10)
xa.connect { parcels.findAll(spec) }
// 6. one transaction
xa.transact {
  sql"UPDATE parcel SET weight_grams = $g WHERE id = $id".update.run()
  events.insert(EventCreator(id, "reweighed"))
}
```

  (`orderBy` on `Spec` is my assumption from the README's "sort and filter"; the README example shows
  `.where`, `.seek("id", SeekDir.Gt, idPosition, SortOrder.Asc)` and `.limit(10)` only. `Spec` takes column
  names as strings.) Joins and group-by are plain `sql"..."` with `.query[(A, B)]`.
- **Transactions by context functions, direct style, no effect type:** "Annotate transactional methods
  with `using DbTx`, and ones that require connections with `using DbCon`. Since `DbTx <: DbCon`, it's
  impossible to call a method with the wrong context." The README shows
  `def runSomeQueries(using DbCon): Vector[User] = runUpdateAndGetUsers()` failing to compile because the
  callee needs `DbTx`. `xa.transact:` "If the function throws, the transaction will be rolled back."
  ZIO and Cats Effect modules wrap the same blocks (`TransactorZIO`, `TransactorCats`).
- Its own positioning (Motivation): "Historically, database clients on the JVM fall into three
  categories. Object Oriented Repositories (Spring-Data, Hibernate); Functional DSLs (JOOQ, Slick, quill,
  zio-sql); SQL String interpolators (Anorm, doobie, plain jdbc). Magnum is a Scala 3 library combining
  aspects of all three".
- Limits stated: nested entities "NO; Magnum only supports deriving flat entity class structures."
  Nothing in the README compares queries with the live schema (no `check`, no codegen). Unique clash:
  NOT VERIFIED (JDBC `SQLException` presumably; the README has only a hand-written
  `INSERT OR IGNORE INTO $u ${u.insertColumns} VALUES ($creator)`).

### Typo, now Typr — generate the code from the database, and from `.sql` files

- `github.com/oyvindberg/typo` now redirects to **https://github.com/typr-dev/typr** ("Seal Your System's
  Boundaries"); README still says "typo - Typed postgres integration for Scala. SQL is king!". Last
  tagged release **v0.31.0, 4 Aug 2025**; last push 24 May 2026. The site https://typr.dev/ says "🚧
  Closed Beta — Typr is in closed beta with public release in early 2026", "typr — v1.0 RC6", and has
  grown from Postgres + Scala to "Java · Kotlin · Scala 2/3" and "PostgreSQL · MariaDB · Oracle · SQL
  Server · DuckDB · DB2 · SQLite · OpenAPI · Avro/Kafka · gRPC". Its comparison page lists the licence as
  "BSL 1.1" (https://github.com/typr-dev/typr/blob/main/site/docs-typr/comparison.md). The docs path
  `typr.dev/docs/` returned 404 on the day; I read the docs' markdown sources in the repo
  (`site/docs-typr/boundaries/databases/`).
- What is generated (`readme.md` there): "Typr DB generates type-safe code from your database schema—row
  types, ID wrappers, repositories, and a SQL DSL"; table: "Row types", "ID types — `UserId`, `OrderId`—
  distinct types that can't be mixed up", "Repositories — Type-safe CRUD operations for every table",
  "SQL DSL", "SQL file bindings — Write `.sql` files, get typed methods", "Test infrastructure — Mock
  repositories, test data generators". The claim: "When you change a column, rename a table, or modify a
  relationship—the compiler shows every impact."
- **SQL files** (`what-is/sql-is-king.md`): "the primary workflow in Typr revolves around writing SQL in
  dedicated SQL files"; "your queries reside in their pure form"; "Your DBA can effortlessly script
  analyses and optimizations." Parameters and overrides are written in the SQL
  (`customization/customize-sql-files.md`):

```sql
-- foo is nullable, by default pg cannot infer nullability
select 1 where :foo = 1;
-- foo is explicitly set to not nullable and `Long`
select 1 where :"foo:Long!" = 1;
select 1 as "foo:Double?" -- rewrite `Int` to `Option[Double]`
```

- **ID types and type flow** (`type-safety/id-types.md`, `type-flow.md`): "For every table with a primary
  key, Typr generates a distinct ID type." "When table B has a foreign key to table A's primary key, Typr:
  1. Uses the same ID type in both places (e.g., `EmployeeId`)". So `parcel.courier_id` would be
  `Option[CourierId]`.
- **The DSL is deliberately small** (`what-is/dsl.md`): "Neither aggregation nor projection is allowed —
  you always work on whole rows. On the other hand, you get predicates, joins, ordering, pagination."
  "Whenever you need more flexibility, you should reach for SQL files". "Generates not-too-terrible SQL".
  "Works both when backed by in-memory stubs and by PostgreSQL". Docs example (verbatim, with result type):

```scala
productRepo.select
  .where(_.`class` === "H ")
  .join(unitmeasureRepo.select.where(_.name.like("name%")))
  .on { case (p, um) => p.sizeunitmeasurecode === um.unitmeasurecode }
  .join(projectModelRepo.select)
  .leftOn { case ((product, _), productModel) => product.productmodelid === productModel.productmodelid }
  .orderBy { case ((product, _), _) => product.productmodelid.asc }
  .toList
// res1: List[Tuple2[Tuple2[ProductRow, UnitmeasureRow], Option[ProductmodelRow]]]
```

  (two `where` lines and one `orderBy` left out here). The left-joined side is `Option[ProductmodelRow]`.
  Task 4 (group-by) is by design a `.sql` file, not the DSL.
- **Test fixtures** (`other-features/testing-with-random-values.md`): "If you enable `enableTestInserts`
  in `typr.Options` you get a `TestInsert` class with a method to insert a row for each table Typr knows
  about. All values **except** IDs and foreign keys are **randomly generated**, but you can override them."
  "The foreign keys force you to create data in the right order". Repositories also have generated mocks
  (`EmailaddressRepoMock.scala` in the blog post), which is how it is tested without a database.
- **Its own admitted limits** (`limitations.md`): "Typr tries to make a guarantee that all generated code
  will not fail with a type error. ... Typr is close to delivering on this, but JDBC makes it *incredibly*
  difficult to get all the details exactly right. In other words, let's call it a strong tendency to get
  it right, for now :)"; "nullability in columns returned by sql files and views is something which may
  never be _entirely_ right. This is mainly due to PostgreSQL being inexact when inferring nullability
  for arbitrary sql." (points to https://github.com/adelsz/pgtyped/issues/375); "Some effort has been made
  in Typr to get a better source of nullability by looking at `explain` plans".
- It generates code *for* doobie, anorm and zio-jdbc rather than replacing them (2023 blog post: "it
  generates code in the shared subset between Scala 2.12, 2.13 and 3.x, and for three different database
  access libraries"). NOT VERIFIED: which Scala database libraries the 2026 beta still targets.

### Constraint types on columns: doobie-refined, Iron

- doobie-refined (`modules/refined` in doobie): a `Meta[F[T, P]]` derived from `Meta[T]` and
  `Validate[T, P]`; on read the value is validated and a failure throws
  `SecondaryValidationFailed` ("validation failed: ...")
  (https://raw.githubusercontent.com/typelevel/doobie/main/modules/refined/src/main/scala/doobie/refined/Instances.scala).
  So a constraint in the Scala type is re-checked on every row read, at run time; nothing ties it to a
  database CHECK constraint.
- Iron (https://github.com/Iltotore/iron, v3.4.1 Oct 2026, Scala 3) has `iron-doobie` ("refined types
  Get/Put/Meta instances for Doobie", https://github.com/Iltotore/iron/blob/main/docs/_docs/modules/doobie.md)
  and `iron-skunk` (https://github.com/Iltotore/iron/blob/main/docs/_docs/modules/skunk.md):

```scala
type Username = String :| Not[Blank]
// refining a codec at usage site
val a: Query[Void, Username] = sql"SELECT name FROM users".query(varchar.refined)
```

  doobie's FAQ shows the related Postgres-domain problem: "Domains with check constraints will type check
  as DISTINCT", needing a hand-written `Meta` to pass the query check. Typr goes the other way and
  generates a type per Postgres domain (`type-safety/domains.md`, not read in detail).

### Others, one paragraph each

- **doobie-typesafe** — https://github.com/arturaz/doobie-typesafe , docs https://arturaz.github.io/doobie-typesafe/ ;
  v0.5.1, 4 Dec 2025; Scala 3 syntax in its docs. Idea: typed column objects interpolated into doobie SQL
  strings, explicitly *not* a query DSL (per its home page: "a typesafe wrapper for doobie", goal "Allow
  you to refer to SQL tables and columns in a typesafe way so that values of the wrong type cannot be
  used"; you still write the SQL and validate with doobie's checker). Table:
  `object Users extends TableDefinition("users") { val id: Column[Int] = Column("id"); val nickname: Column[Option[String]] = Column("nickname") }`;
  query: `sql"SELECT $columns FROM $t WHERE ${t.id === 42}"` then `querySql.queryOf(columns)`, so the
  selected columns and the row type cannot disagree ("You can not mix up the order of the columns in the
  query and their types."). `t.nickname === None` renders `nickname IS NULL`. For left joins: "one side,
  which was previously non-nullable, becomes nullable. To deal with that, use `.option`". Same family as
  Magnum's `TableInfo`, with types on the columns.
- **skunk-tables** — https://github.com/foldables-io/skunk-tables ; last commit 31 Mar 2024 (looks
  dormant). "a high-level type-safe wrapper over Skunk"; motivation: "sometimes we need to write a lot of
  boilerplate SQL with decoders and Scala's type system doesn't prevent anyone from writing non-sense in
  there". Idea: a `Table` built by macro from a case class, with string literals checked at compile time:
  `Table.of[Person].withName("persons").withPrimary("id").withDefault("id").build` — "All string-literals
  are obviously type-checked. It means you cannot misspell the column name". Its warning shows the cost:
  "It's generally a bad idea to annotate anything coming from the library with its types ... table's type
  in fact is much more complicated and plain `Table[Person]` erases a lot of information." Scala 3 only.
- **sqala** — https://github.com/wz7982/sqala , docs https://sqala.cn/ ; v0.9.2, 30 Nov 2026, active
  (commit 21 Dec 2026); Scala 3 only; README in Chinese (my translation). A collection-style DSL over
  plain case classes (`from(User).filter(u => u.id === 1).map(u => u.name)`), results as **named tuples**
  (`from(User).map(u => (id = u.id))` has type `List[(id: Int)]`), and — its distinct idea — **SQL
  semantic rules in the type system**: compile errors for an aggregate in WHERE
  (`from(A).filter(a => a.x > count())`), a non-grouped column beside an aggregate
  (`from(A).map(a => (a.x, count()))`), nested aggregates (`count(sum(a.x))`), a multi-row subquery used
  as an expression. The README limits the claim to what is decidable at compile time, excluding dynamic
  queries, native SQL, `unsafeExpr` and schema drift. Forum thread:
  https://users.scala-lang.org/t/sqala-compile-time-sql-for-scala-3-with-named-tuples-and-semantic-checking/10837 (not read).
- **TyQL** — https://github.com/aherlihy/tyql (research artifact; last commit 7 Jan 2026, no releases;
  README is benchmark-reproduction instructions). Paper "Language-Integrated Recursive Queries", Herlihy,
  Shaikhha, Ailamaki, Odersky, https://arxiv.org/abs/2504.02443 (ECOOP 2026). From the search summary of
  the paper, **not read in full**: data model as Scala 3 named tuples (Scala 3.6), type-level pattern
  matching instead of macros, and compile-time rejection of unsafe *recursive* queries ("TyQL rejects
  unsafe queries; only safe queries generate SQL"). Talk: "Macro-Free Type-Safe Database Queries in
  Scala", Scala Days 2025. NOT VERIFIED: the named-tuples SIP's own query example.
- **Tyqu** — https://github.com/KuceraMartin/tyqu ; v0.1.0, last commit 11 Sep 2023 (dormant; an EPFL
  master's thesis per the search summary). Tables are objects (`object Books extends Table: val id =
  Column[Int](primary = true) ... lazy val author = ManyToOne(Authors, authorId)`); queries are
  `from(Authors).filter(_.birthYear > 1980).sortBy(_.lastName).limit(10)`. Distinct idea: declared
  relations navigated without writing joins ("a convenient way to refer to related tables without
  explicitly writing joins").
- **ScalikeJDBC** — https://github.com/scalikejdbc/scalikejdbc ; 4.3.5, 16 Aug 2025, commits to 22 Dec
  2026 (maintained). SQL interpolation plus `SQLSyntaxSupport`: a companion object
  `object Member extends SQLSyntaxSupport[Member] { override val tableName = "members"; def apply(rs: WrappedResultSet) = ... }`
  and `val m = Member.syntax("m")`; `withSQL { select.from(Member as m).where.eq(m.name, name) }`. Per
  https://scalikejdbc.org/documentation/sql-interpolation.html (via a fetch summary; quotes as returned):
  column names are "achieved by loading from metadata, which is cached upon the first access to the
  table"; field access uses Type Dynamic ("you can call undefined methods like `m.groupId`"), with a macro
  check that "the case field name must match one of the primary constructor argument names", and "If a
  column name doesn't exist, an `InvalidColumnNameException` will be thrown." Generated SQL shown:
  `select m.id as i_on_m, m.name as n_on_m from members m`. Distinct idea: column names from the live
  database at run time, field names checked by macro, values extracted by hand from a result set.
- **Anorm** — https://github.com/playframework/anorm ; 3.1.0, 14 Jun 2026, maintained under Play. "a
  simple data access layer that uses plain SQL to interact with the database and provides an API to parse
  and transform the resulting datasets." Distinct idea: row *parsers* (combinators) over plain SQL; no
  schema knowledge. Details NOT VERIFIED beyond the README.
- **Relate** — https://github.com/lucidsoftware/relate ; 5.1.0, Jan 2025, last commit Feb 2025. "a
  lightweight, blazingly fast database access layer for Scala that abstracts the idiosyncricies of the
  JDBC while keeping complete control over the SQL." `sql"SELECT email FROM users WHERE id in ($ids)".asMap { row => row.long("id") -> row.string("email") }`:
  columns fetched by name string from a row. No typing idea beyond that.
- **Squeryl** — https://github.com/squeryl/squeryl , https://www.squeryl.org/ ; v0.11.0, 12 Jun 2026,
  commits to 21 Dec 2026 (kept alive). "A Scala ORM and DSL for talking with Databases with minimum
  verbosity and maximum type safety"; claim: "Squeryl statements that pass compilation won't fail at
  runtime." An early (Scala 2) embedded DSL; details NOT VERIFIED.
- **zio-sql** — now https://github.com/zio-archive/zio-sql (**archived**; last release v0.1.2, Feb 2023;
  last commit May 2024). "ZIO SQL does not need any macros or plug-ins to operate (everything is a
  value!)"; "utilizes reified lenses, contravariant intersection types, and in-query nullability";
  "Unlike Slick, the intention is to use names resembling SQL instead of trying to mimic the Scala
  collections." Never left "Current status: Non-production release".
- **ldbc** — https://github.com/takapi327/ldbc ; v0.8.1, Dec 2026, active, a Typelevel affiliate project;
  Scala 3 only. "Pure functional JDBC layer with Cats Effect 3 and Scala 3", with its own MySQL wire
  connector (JVM, Scala.js, Native) beside a JDBC one, and modules `ldbc-query-builder`, `ldbc-schema`,
  `ldbc-codegen`. In effect doobie plus Skunk's no-JDBC idea, for MySQL. Details of its schema DSL NOT
  VERIFIED.
- **jOOQ from Scala** — https://www.jooq.org/ ; 3.21.10, 17 Nov 2026 (Java; commercial licence for some
  databases per Typr's comparison). Schema-first code generation of table and column constants
  (`BOOK.ID`, `AUTHOR as "x"`), then a Java DSL that reads like SQL; the manual page
  https://www.jooq.org/doc/latest/manual/getting-started/jooq-and-scala/ shows Scala infix use with
  `org.jooq.scalaextensions.Conversions._` for operators (`BOOK.AUTHOR_ID === x.ID`,
  `BOOK.TITLE || " abc"`). That page is old (it imports `collection.JavaConversions._` and lists "Scala
  Macros (soon to come)"). Typr's comparison says of jOOQ: "All IDs are raw types (`Long`, `UUID`)" and
  "Nullable by default" — a competitor's description, not checked against jOOQ's docs.

### Where each one puts the schema knowledge

| Source of truth | Checked when | Libraries |
|---|---|---|
| SQL string + row type written by hand | a test per query, against a live database | doobie (`check`) |
| SQL string + codecs naming Postgres types | automatically, each prepare, against the live database | Skunk |
| Annotated case class; names interpolated into SQL | compile time for names only | Magnum (`TableInfo`), doobie-typesafe, skunk-tables |
| The live database, read by a generator | generation time; then the compiler | Typr/Typo, jOOQ, ldbc-codegen |
| `.sql` files typed by asking the database | generation time | Typr/Typo |
| Scala table/case-class definitions + typed DSL | compile time (never against the database) | sqala, TyQL, Tyqu, Squeryl, zio-sql, ScalikeJDBC QueryDSL |

---

## Could not verify

- A printed example of Skunk's column-mismatch message in its docs: not present in the current site; the
  message parts above are quoted from the source that builds it.
- Skunk: behaviour and message when NULL meets a decoder without `.opt`; testing without a database; any
  written design retrospective; compile-time figures.
- doobie: the release in which the package became `org.typelevel.doobie`; an authors' statement on why
  checking is test-time; whether a caught unique violation needs a savepoint; an official database-free
  test story.
- Magnum: `Spec.orderBy` (my assumption); how a unique violation surfaces.
- Typr: which Scala libraries the 2026 closed beta targets; the docs site itself (404), read from repo
  markdown instead; generated code samples (the docs load them from components, not inline).
- TyQL paper and the named-tuples SIP query example: only search summaries seen.
- ScalikeJDBC quotes came through a fetch summary, not raw page text.
- Anorm, Squeryl, ldbc, Relate: README-level only. jOOQ's Scala code generator: not read.
- GitHub's API rate limit ran out midway; release dates for the "others" come from each repo's public
  `releases.atom` / `commits.atom` feeds.
