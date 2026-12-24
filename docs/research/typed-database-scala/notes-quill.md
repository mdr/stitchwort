# Quill (Scala 2, zio-quill) and ProtoQuill (Scala 3): evidence notes

Read on 24 Dec 2026. Sources are the `master` branch of github.com/zio/zio-quill at commit
`54eca089` (23 Dec 2026), fetched as raw files and a shallow clone, plus the pages named below.
Short names used for the docs, all under https://github.com/zio/zio-quill/blob/master/docs/
(rendered at https://zio.dev/zio-quill/):

- WQ = `writing-queries.md` (https://zio.dev/zio-quill/writing-queries)
- CTX = `contexts.md` (https://zio.dev/zio-quill/contexts)
- EXT = `extending-quill.md` (https://zio.dev/zio-quill/extending-quill)
- PERF = `compiler-performance.md` (https://zio.dev/zio-quill/compiler-performance)
- GEN = `code-generation.md`, LOG = `logging.md`, SLICK = `quill-vs-slick.md`
- PQ = ProtoQuill README, https://github.com/zio/zio-protoquill/blob/master/README.md
  (the same text is now also at `zio-protoquill/README.md` inside zio-quill)

All quotes are exact unless marked. "My adaptation" = I rewrote a documented example for the
courier/parcel/event schema; none of my adaptations were compiled.

## 0. Versions, releases, maintenance state

| Line | Latest release found | Date | Source |
|---|---|---|---|
| Quill, Scala 2 (`io.getquill:quill-core_2.13`) | 4.8.5 on Maven Central | 2024-11-24 | https://repo1.maven.org/maven2/io/getquill/quill-core_2.13/ |
| Quill, Scala 2, GitHub release tag | v4.8.6 | 2025-07-17 | https://api.github.com/repos/zio/zio-quill/releases |
| ProtoQuill, Scala 3 (`dev.zio:quill-sql_3`) | 4.9.0 | 2026-10-27 | https://repo1.maven.org/maven2/dev/zio/quill-sql_3/ and https://github.com/zio/zio-protoquill/releases |
| ProtoQuill previous (`io.getquill:quill-sql_3`) | 4.8.6 | 2024-10-30 | https://repo1.maven.org/maven2/io/getquill/quill-sql_3/maven-metadata.xml |

- NOT VERIFIED: that Scala 2 Quill 4.8.6 reached Maven Central. The `io.getquill/quill-core_2.13`
  directory listing I fetched ends at 4.8.5, and `dev/zio/quill-core_2.13/` returned 404. So the
  newest Scala 2 artifact I could confirm is 4.8.5 (Nov 2024); there is no Scala 2 release under
  `dev.zio` yet.
- Scala 3 support: yes, through ProtoQuill, a separate rewrite. Quill README: "ProtoQuill
  provides Scala 3 support for Quill rebuilding on top of new metaprogramming capabilities from
  the ground up! It is published to maven-central as the `quill-<module>_3` line of artifacts."
  (https://github.com/zio/zio-quill/blob/master/README.md)
- ProtoQuill 4.9.0 release notes: "**Artifacts are published under `dev.zio`, not
  `io.getquill`.**" and "**Built with Scala 3.9.0.** Compatibility with Scala 3.8 or earlier is
  not guaranteed." (https://github.com/zio/zio-protoquill/releases, v4.9.0)
- Package rename on master: commit "Rename package io.getquill to zio.quill (#3442)", 6 Oct 2026
  (https://github.com/zio/zio-quill/pull/3442). The docs on master therefore say
  `import zio.quill._`; the released Scala 2 artifacts (4.8.5) use `io.getquill`. NOT VERIFIED
  whether the 4.9.0 Scala 3 jar already uses `zio.quill` (the README on master pairs
  `"dev.zio" %% "quill-jdbc" % "4.9.0"` with `import zio.quill._`).
- The two repos were merged two days before this reading: PR "Merge protoquill" (#3525, merged
  2026-12-22, author mberndt123): "Merges Protoquill into the zio-quill repo so releases are
  easier to coordinate. The Scala 3 sources of zio-protoquill become the Scala 3 rows of the
  corresponding zio-quill modules, so `quill-sql_3`, `quill-jdbc_3`, `quill-zio_3` etc. are now
  built and published from this repo." (https://github.com/zio/zio-quill/pull/3525). This is
  what Ioffe predicted in 2020: "Eventually, Proto-Quill will be merged to the proper Quill
  codebase and become Quill 4." (https://contributors.scala-lang.org/t/quill-dotty-update/4080,
  26 Feb 2020).
- Maintainers listed in the README: "@deusaquilus (lead maintainer)", "@fwbrasil (creator)",
  @jilen, @juliano, @mentegy, @mdedetrich. Badge: "Production Ready".
- Evidence of a long quiet spell, then a revival:
  - Two years between Scala 3 releases (4.8.6 Oct 2024 → 4.9.0 Oct 2026). Issue "Request: cut a
    release of the Scala 3 line (87 commits since v4.8.6, includes the #720 compile-time fix)",
    28 Aug 2026: "`master` is 87 commits ahead of `v4.8.6`, which was cut on 2024-10-30."
    Collaborator reply, 3 Dec 2026: "We're working on a release."
    (https://github.com/zio/zio-protoquill/issues/783)
  - A community fork, announced 8 Mar 2026 by li-nkSN (a collaborator on the repo): "I have the
    perception that the core maintainers have left the project and that it's become a burden on
    it's community." (https://users.scala-lang.org/t/li-nk-quill-protoquilll-now-available/12230)
  - Same person, 12 Jun 2026: "It's my opinion that kyo-sql, if released. Will be the most
    promising next generation SQL library by the quill project lead."
    (https://github.com/zio/zio-protoquill/pull/720). NOT VERIFIED: I found no primary source
    for a "kyo-sql" project or for any statement by Ioffe or Brasil about Quill's future.
  - A maintainer in 2023: "maintaining Quill is already challenging, so I'm trying to remove as
    many things as possible" and "simplify the life of the people making and maintaining Quill
    on their free time" (guizmaii, https://github.com/zio/zio-quill/issues/2881; the jasync
    modules were dropped three weeks later).
  - Since late Nov 2026 the repo is busy again: about twenty PRs by mberndt123 in a month (bug
    fixes, CI, the merge), listed at https://github.com/zio/zio-quill/pulls?q=is%3Apr.
  - Repo figures (GitHub API, 24 Dec 2026): zio-quill 2,167 stars, 297 open issues, not
    archived; zio-protoquill 229 stars, 28 open issues, not archived.

## 1. The two libraries: what is the same, what differs

Same: the query language (`query[T]`, `filter`, `map`, joins, `lift`, `infix`/`sql"..."`), the
AST, normaliser and SQL dialects (shared `quill-engine`), and the idea that a `run` call turns
the quoted code into an SQL string while compiling.

| | Quill (Scala 2) | ProtoQuill (Scala 3) |
|---|---|---|
| Mechanism | whitebox macros; the AST rides in a type refinement | `inline def` plus Scala 3 macros |
| How a query stays compile-time | `val q = quote { ... }` with NO type annotation | `inline def q = quote { ... }` |
| What makes it dynamic | widening the type: `val q: Quoted[Query[Circle]]` | a plain `val`/`def` instead of `inline def` |
| Where `quote`, `query` come from | the context: `import ctx._` | `import zio.quill._` (no context needed) |
| `quote` needed? | yes (implicit inside `run`) | optional if everything is `inline def` |
| Lifts | `lift(x)` needs the context's encoders | `lift`, plus `lazyLift` (encoder found at `run`) |
| Row encoding | hand-built macro derivation | Scala 3 typeclass derivation (Mirrors) |
| Extensions | `implicit class` on `Query[T]` | `extension (inline ...) inline def`; implicit classes not supported |
| Query probing against a DB | `with QueryProbing` | not present (see e.) |
| IO monad with effect tracking | yes | NOT VERIFIED (see i.) |

Quotes behind the table:

- Scala 2, WQ "Compile-time quotations": "Quotations are both compile-time and runtime values.
  Quill uses a type refinement to store the quotation's AST as an annotation available at
  compile-time and the `q.ast` method exposes the AST as runtime value." and "It is important
  to avoid giving explicit types to quotations when possible. For instance, this quotation
  can't be read at compile-time as the type refinement is lost:"
  ```scala
  // Avoid type widening (Quoted[Query[Circle]]), or else the quotation will be dynamic.
  val q: Quoted[Query[Circle]] = quote {
    query[Circle].filter(c => c.radius > 10)
  }
  ctx.run(q) // Dynamic query
  ```
  "Quill falls back to runtime normalization and query generation if the quotation's AST can't
  be read at compile-time."
- Scala 3, PQ "Introduction": "most Queries written in Scala2-Quill should work readily in
  ProtoQuill but they will become Dynamic. Change them to `inline def` expressions and they
  should once-again be compile-time".
- PQ "Migration Notes":
  ```scala
  val people = quote { query[Person] }
  val joes = quote { people.filter(p => p.name == "Joe") }
  run(joes) // Dynamic Query Detected
  ```
  versus
  ```scala
  inline def people = quote { query[Person] }
  inline def joes = quote { people.filter(p => p.name == "Joe") }
  run(joes) // SELECT p.name, p.age FROM Person p WHERE p.name = 'Joe'
  ```
- PQ "Quotation is (Mostly) Optional": "If all parts of a Query are `inline def`, quotation is
  not strictly necessary". PQ "Shareable Code": "Since quotation of `inline def` code is
  optional, Quill expressions can share code with regular Scala constructs."
  ```scala
  inline def onlyJoes(p: Person) = p.name == "Joe"
  run( query[Person].filter(p => onlyJoes(p)) )
  val people: List[Person] = ...
  val joes = people.filter(p => onlyJoes(p))
  ```
- PQ: "You *do not* need to import a context in ProtoQuill to make a quoation, just
  `zio.quill._`. Contexts are only needed for lifting."
- PQ `lazyLift`: "Unlike `lift`, `lazyLift` does not require a encoder to be imported at the
  call-site because it delays summoning the encoder until the `run` function." Limit: "Dynamic
  Queries do not work with `lazyLift`."
- PQ feature list: "Batch Insert, Batch Update, and Batch Delete Actions, both Compile-Time and
  Runtime! (Scala2-Quill only supports Compile-Time batch queries)"; new: "Custom Parsing",
  "Co-Product Rows (Highly experimental, use with caution!)", "Caliban-Integration". "Not
  Supported: Implicit class based extensions." "Planned Future Support - OrientDB Contexts -
  Spark Context".
- PQ `filterByKeys` (new in Scala 3): `query[Person].filterByKeys(values)` with a
  `Map[String, String]` gives `WHERE (p.firstName = ? OR ? IS NULL) AND ... AND true`.
- PQ custom parser: a `Parser.Clause[Ast]` matching `'{ ($i: Int)**($j: Int) }`; "these to
  steps need to be done in a *separate compilation unit*".
- Why inline: PQ "Rationale for Inline" says only "have a look at the video ... A more thorough
  explination is TBD." Ioffe's 2020 design post gives the reasons (section k).
- The README contradicts itself on upserts: it lists "SQL OnConflict Clauses" under "Currently
  Supported" and later says "The `onConflict` instructions are not yet supported in
  ProtoQuill." The code has Scala 3 tests for them
  (`quill-jdbc-test-postgres/src/test/scala-3/zio/quill/context/jdbc/postgres/OnConflictJdbcSpec.scala`),
  so the second sentence looks stale.

## 2. The six tasks

Declarations used below (my adaptation of WQ "Schema" and CTX "Naming strategy"):

```scala
import java.time.Instant
case class Courier(id: Long, name: String)
case class Parcel(id: Long, trackingCode: String, courierId: Option[Long],
                  weightGrams: Int, createdAt: Instant)
case class Event(id: Long, parcelId: Long, kind: String, at: Instant)

// Scala 2
val ctx = new PostgresJdbcContext(SnakeCase, "ctx")   // CTX: "lazy val ctx = new MysqlJdbcContext(SnakeCase, "ctx")"
import ctx._
```

`SnakeCase` maps `trackingCode` to `tracking_code` (CTX table: "`zio.quill.naming.SnakeCase` |
someIdent -> some_ident"; PQ: "// SnakeCase turns firstName -> first_name"). In ProtoQuill
every `val q = quote {...}` below becomes `inline def q = quote {...}` and `quote`/`query` come
from `import zio.quill._`. NOT VERIFIED: that an `Instant` column needs no extra encoder import
in each context.

**1. A row by id.** Adapted from WQ "Lifted values": "`def biggerThan(i: Float) = quote {
query[Circle].filter(r => r.radius > lift(i)) }` / `ctx.run(biggerThan(10)) // SELECT r.radius
FROM Circle r WHERE r.radius > ?`".

```scala
def parcelById(id: Long) = quote { query[Parcel].filter(p => p.id == lift(id)) }
val found: Option[Parcel] = ctx.run(parcelById(42L)).headOption   // run gives List[Parcel]
// expected shape: SELECT p.id, p.tracking_code, ... FROM parcel p WHERE p.id = ?
```
There is no "one row" result type in the docs I read: a query's `run` returns a `List`.

**2. Filtered, ordered, limited.** Adapted from WQ "sortBy" (`query[Person].sortBy(p =>
p.age)(Ord.descNullsLast)` → "ORDER BY p.age DESC NULLS LAST") and "drop/take"
(`query[Person].drop(2).take(1)` → "LIMIT 1 OFFSET 2").

```scala
def heavy(min: Int) = quote {
  query[Parcel].filter(p => p.weightGrams > lift(min))
    .sortBy(p => p.createdAt)(Ord.desc)
    .take(20)
}
ctx.run(heavy(1000))   // List[Parcel]
```
Note the docs' default ordering prints `ASC NULLS FIRST`: "SELECT p.id, p.name, p.age FROM
Person p ORDER BY p.age ASC NULLS FIRST". Comparing date/time columns with `>` is a known
weak spot (issue title "Date/Time types fail to compile with comparison operators",
https://github.com/zio/zio-protoquill/issues/208, closed), so the filter here is on an Int.

**3. Inner join, left join, type of the nullable side.** Adapted from WQ "applicative joins":

```scala
// docs' original
val q = quote { query[Person].leftJoin(query[Address]).on((p, a) => p.id == a.fk) }
ctx.run(q) //: List[(Person, Option[Address])]
// SELECT p.id, p.name, a.street, a.zip, a.fk
// FROM Person p LEFT JOIN Address a ON p.id = a.fk
```
```scala
// my adaptation; courier_id is nullable so the ON uses exists (WQ "exists")
val inner = quote {
  query[Parcel].join(query[Courier]).on((p, c) => p.courierId.exists(_ == c.id))
}                                  // run: List[(Parcel, Courier)]
val left = quote {
  query[Parcel].leftJoin(query[Courier]).on((p, c) => p.courierId.exists(_ == c.id))
}                                  // run: List[(Parcel, Option[Courier])]
```
The nullable side is the whole row in an `Option`: `(A, Option[B])`; right join gives
`(Option[A], B)`, full join `(Option[A], Option[B])` (WQ). Three join styles exist (WQ "joins"):
applicative `query[A].join(query[B]).on(_.id == _.fk)`; implicit (`for` with `if`), of which
WQ says "What's the catch? They can only do inner-joins."; and flat joins:
```scala
for {
  p <- query[Person]
  a <- query[Address].join(a => a.fk == p.id)
  c <- query[Company].leftJoin(c => c.zip == a.zip)
} yield (p,a,c)
ctx.run(q) //: List[(Person, Address, Option[Company])]
```
Limits on the `Option` side (WQ "Optional Tables"): "only the `map` and `flatMap` methods are
available on outer-joined tables" and "You cannot null-check a whole table!"; one writes
`a.map(_.street).isDefined`.

**4. Group-by with aggregate.** Adapted from WQ "groupByMap": "The `groupByMap` method is the
preferred way to do grouping in Quill." Original: `query[Person].groupByMap(p => p.name)(p =>
(p.name, max(p.age)))` → "SELECT p.name, MAX(p.age) FROM Person p GROUP BY p.name".

```scala
val eventsPerParcel = quote {
  query[Event].groupByMap(e => e.parcelId)(e => (e.parcelId, count(e.id)))
}                                   // run: List[(Long, Long)], my adaptation
// older, collection-like form straight from the docs' shape:
val q2 = quote { query[Event].groupBy(e => e.parcelId).map { case (pid, es) => (pid, es.size) } }
// docs: "SELECT p.age, COUNT(*) FROM Person p GROUP BY p.age"
```
Unchecked: "Note that it is a requirement in SQL for every column in the selection (without an
aggregator) to be in the `GROUP BY` clause. If it is not, an exception will be thrown by the
database. Quill does not (yet!) protect the user in this situation." (WQ)

**5. Insert that may clash with the unique key.** Adapted from WQ "insert or update (upsert,
conflict)": "Upsert is supported by Postgres, SQLite, MySQL and H2 `onConflictIgnore` only".
Original: `query[Product].insert(_.id -> 1, _.sku -> 10).onConflictIgnore(_.id)` → "INSERT INTO
Product AS t (id,sku) VALUES (1, 10) ON CONFLICT (id) DO NOTHING".

```scala
def addParcel(p: Parcel) = quote {
  query[Parcel].insertValue(lift(p)).onConflictIgnore(_.trackingCode)
}
val rows: Long = ctx.run(addParcel(p))   // 1 inserted, 0 on clash
```
How the clash is seen:
- With `onConflictIgnore`: as the row count. The shared test expects `res1 = 1`, `res2 = 0` for
  the same insert run twice
  (https://github.com/zio/zio-quill/blob/master/quill-sql-test/src/test/scala-2/zio/quill/context/sql/base/OnConflictSpec.scala).
  WQ on plain inserts: "`ctx.run(a) // = 1 if the row was inserted 0 otherwise`".
- `onConflictUpdate(_.id)((t, e) => t.sku -> (t.sku + e.sku))` gives "ON CONFLICT (id) DO
  UPDATE SET sku = (t.sku + EXCLUDED.sku)"; MySQL gets "INSERT IGNORE" / "ON DUPLICATE KEY
  UPDATE" (WQ).
- Without it: nothing typed. In the blocking JDBC context the driver's exception propagates
  (NOT VERIFIED by a doc sentence; `JdbcContext.transaction` rethrows with `throw e`). In the
  ZIO context it is the error channel: "the result of a `run` call is `ZIO[DataSource,
  SQLException, T]`" (CTX). No `Either` or constraint-specific error type appears in the docs.

**6. Partial update plus insert in one transaction.** Adapted from WQ "Using specific columns
(via update)" (`query[Person].filter(p => p.id == lift(999)).update(_.age -> lift(18))` →
"UPDATE Person SET age = ? WHERE id = ?") and CTX "transactions":

```scala
// blocking JDBC: thread-local connection
ctx.transaction {
  ctx.run(query[Parcel].filter(_.id == lift(pid)).update(_.courierId -> lift(Option(cid))))
  ctx.run(query[Event].insertValue(lift(Event(0L, pid, "assigned", now))))
}
```
CTX: "The `JdbcContext` provides thread-local transaction support" and "The body of
`transaction` can contain calls to other methods and multiple `run` calls since the transaction
is propagated through a thread-local." Signature: `def transaction[T](f: => T)`
(`quill-jdbc/src/main/scala-2/zio/quill/context/jdbc/JdbcContext.scala`, line 105).

```scala
// ZIO (docs' own example, CTX "ZIO ... transactions")
val trans =
  ctx.transaction {
    for {
      _ <- ctx.run(query[Person].delete)
      _ <- ctx.run(query[Person].insertValue(Person("Joe", 123)))
      p <- ctx.run(query[Person])
    } yield p
  } //returns: ZIO[Connection, Throwable, List[Person]]
```
An auto-generated id would use `insertMeta[Event](_.id)` or `.returningGenerated(_.id)` (EXT
"Excluding Columns from Insert"; WQ "returningGenerated").

## 3. Questions a to k

**a. How is a table declared; what is written twice?** Only a case class. WQ: "The database
schema is represented by case classes. By default, quill uses the class and field names as the
database identifiers". README: "**Boilerplate-free mapping**: The database schema is mapped
using simple case classes." Names are bent by a naming strategy on the context (`SnakeCase`
etc.) or per table: `querySchema[Circle]("circle_table", _.radius -> "radius_column")` (WQ), or
an implicit `schemaMeta[Person]("people", _.id -> "person_id")` (EXT); in Scala 3 `inline given
SchemaMeta[Person] = schemaMeta("PersonTable", _.name -> "nameRow")` (PQ). EXT: "By default,
quill expands `query[Person]` to `querySchema[Person]("Person")`." Nothing is written twice in
Scala; what is duplicated is the database's DDL, by hand or by codegen (GEN: "the code
generator takes schemas like this ... Producing objects like this: `case class Person(id: Int,
firstName: Option[String], lastName: Option[String], age: Int)`"; "Currently, it only supports
JDBC"). Keys, uniqueness and foreign keys are not declared anywhere in Scala.

**b. How does a column become a typed value?** Quoted code. A column is just the field of the
case class, used inside a quoted lambda with ordinary Scala operators; a macro reads the
syntax tree. README: "Queries are defined inside a `quote` block. Quill parses each quoted
block of code (quotation) at compile time and translates them to an internal Abstract Syntax
Tree (AST)". SLICK: "Quill's DSL is a macro-based quotation mechanism, allowing usage of Scala
types and operators directly ... On the other hand, Slick provides a DSL that requires lifting
of types and operations to the DSL counterparts at runtime." So there is no `Rep[T]` and no
`T[_]`: `p.age > 18` is `Int > Int`. Run-time values enter with `lift`: "A runtime value can be
lifted to a quotation through the method `lift`" (WQ). Values are read and written by
`Encoder`/`Decoder` instances from the context; custom types use `MappedEncoding` (EXT, PERF).

**c. The query's type; does it compose?** `Quoted[Query[T]]` (also `Quoted[T => ...]` for
quoted functions, `EntityQuery[T]`, `Quoted[Action[...]]`). In Scala 2 the useful type is the
unnamed refinement, which is why annotations are discouraged (section 1). It composes:
- quotation inside quotation, WQ: "A quotation can be a simple value: `val pi =
  quote(3.14159)` And be used within another quotation".
- reusable quoted functions, WQ: `val area = quote { (c: Circle) => { val r2 = c.radius *
  c.radius; pi * r2 } }`, and "Quill's normalization engine applies reduction steps before
  translating the quotation to the target language."
- generic helpers, WQ: "Scala doesn't have support for high-order functions with type
  parameters. It's possible to use a method type parameter for this purpose: `def existsAny[T]
  = quote { (xs: Query[T]) => (p: T => Boolean) => xs.filter(p(_)).nonEmpty }`".
- Scala 3: plain `inline def` functions, extension methods and typeclasses (PQ "Advanced
  Example": `trait Filterable[F[_]]` with `inline def filter`), which the README says give
  "compile-time generation of Quill Queries".
- Nested data is restricted: no query returning a collection per row is documented; results
  are flat tuples/case classes (compare the LINQ paper's "flat relation type", section 4).
- A known composition failure (open since 2019): "Dynamic query using a runtime parameter fails
  after compilation with "The monad composition can't be expressed using applicative joins""
  (https://github.com/zio/zio-quill/issues/1353). WQ also documents a run-time
  `IllegalArgumentException` when mixing join styles: "requirement failed: Found an `ON` table
  reference of a table that is not available: Set(p). The `ON` condition can only use tables
  defined through explicit joins."

**d. NULL.** `Option`. WQ: "Option objects are used to encode nullable fields." Supported
inside quotes: `isDefined`/`isEmpty` ("WHERE a.fk IS NOT NULL"), `exists`, `forall`,
`filterIfDefined`, `map`, `flatMap`, `flatten`, `getOrElse`, `orNull`/`getOrNull`.
- SQL's three-valued logic is leaned on, not hidden: "In many cases, Quill tries to rely on the
  null-fallthrough behavior that is ANSI standard: `null == null := false`, `null == [true |
  false] := false`. This allows the generated SQL for most optional operations to be simple."
- `exists`: `a.fk.exists(_ == p.id)` gives "ON a.fk = p.id", and "the `exists` method does not
  cause the generated SQL to do an explicit null-check in order to express the `False` case.
  This is because Quill relies on the typical database behavior of immediately falsifying a
  statement that has `null` on one side of the equation."
- `forall`: "Use this method in boolean conditions that should succeed in the null case." →
  "WHERE p.name IS NULL OR p.name <> 'Joe'".
- `==` is Scala's, not SQL's: "either `T == T` or `Option[T] == Option[T]` is supported"; the
  table gives `None == None` → `true`, and `r.status == r.otherStatus` becomes "WHERE r.status
  IS NULL AND r.otherStatus IS NULL OR r.status = r.otherStatus". `n.status != Option("RUNNING")`
  → "WHERE n.status IS NULL OR n.status <> 'RUNNING'". Mixed types: "`Some[T]` | `Some[R]` |
  `==` | Exception thrown."
- For SQL semantics: "you can import `===` (and `=!=`) from `Context.extras`. These operators
  work across `T` and `Option[T]`", failing "the comparison if either side is null".
- A past change of meaning is admitted: "Note that the behavior of Optionals has recently
  changed to include stricter null-checks", with a compile-time notice "Conditionals inside of
  Option.[map | flatMap | exists | forall] will create a `CASE` statement in order to properly
  null-check the sub-query" and "expressions that relied on the broken behavior ... need to be
  modified". Dialects differ too: "This is not true of all databases (e.g. Oracle), forcing
  Quill to return the longer expression with explicit null-checking."
- `orNull`/`getOrNull` let one "pretend that a nullable-field is not actually nullable".

**e. What stays unchecked until it runs; is anything compared with the real schema?**
- By default nothing knows the database. The case classes are trusted: a wrong table or column
  name, column type or nullability compiles and fails when run.
- Scala 2 has opt-in probing, WQ "Query probing": "Query probing validates queries against the
  database at compile time, failing the compilation if it is not valid. The query validation
  does not alter the database state. This feature is disabled by default. To enable it, mix
  the `QueryProbing` trait to the database configuration: `object myContext extends
  YourContextType with QueryProbing`". Costs: "The context must be created in a separate
  compilation unit in order to be loaded at compile time" and "The configurations
  correspondent to the config key must be available at compile time." In code the JDBC `probe`
  is `withConnection(conn => Using.resource(conn.createStatement)(_.execute(sql)))` wrapped in
  `Try` (`JdbcContext.scala`, line 100). NOT VERIFIED: how executing the statement avoids
  changing state (I did not read the caller that prepares the probe string).
- ProtoQuill: the hook is commented out, `// def probe(statement: String): Try[_]`
  (`quill-sql/src/main/scala-3/zio/quill/context/Context.scala`, line 72), and no
  `QueryProbing` use appears in the Scala 3 SQL sources; so no schema check in Scala 3, as far
  as the code shows. NOT VERIFIED by a maintainer statement.
- Codegen from the schema (GEN) is the other link to the real database; it is a Scala 2.13
  module in the build (`lazy val codegen = aggregateProject("codegen",
  scala213(codegenModules))`, build.sbt).
- Also unchecked: GROUP BY validity (task 4); anything in `infix`; dynamic queries (SQL not
  built until run time); mixed join styles (c.); `Some[T] == Some[R]` ("Exception thrown").
- Silent fallback to dynamic: in Scala 2 the only sign is an info message, `c.info("Dynamic
  query")` (`quill-core/src/main/scala/zio/quill/context/ContextMacro.scala`, line 127), shown
  only while macro logging is on. In Scala 3 it is `"Dynamic Query Detected (compiled in
  ${timeTaken}ms)"`, also only `if (tryStatic.isEmpty && ...debugEnabled)`
  (`StaticTranslationMacro.scala`, line 299). A flag to make it an error was proposed by Ioffe
  in 2022 and is still open: "implement optional functionality to fail if dynamic queries are
  detected." (https://github.com/zio/zio-protoquill/issues/156). ProtoQuill 4.9.0 notes:
  "Dynamic-query detection message is no longer printed during macro expansion (#473)", after
  the complaint "Flag quill.macro.log does not silence logs about quill dynamic queries" (#470).
- Dynamic queries cost at run time: WQ "Quill is super fast for static queries ... But there is
  significant impact for dynamic queries. Normalization caching was introduced to improve the
  situation". The issue behind it: "Execution of dynamic query can be even 45 times longer than
  the same query invoked statically." (https://github.com/zio/zio-quill/issues/2040, Dec 2020).

**f. The generated SQL and who controls it.** The compiler prints it. README: "The `ctx.run`
call reads the quotation's AST and translates it to the target language at compile time,
emitting the query string as a compilation message. As the query string is known at compile
time, the runtime overhead is very low and similar to using the database driver directly."
It can go to a file: "use the `-Dquill.log.file=queries.sql`" (LOG), with entries headed `--
file: .../Example.scala:9:19`. Documented output is flat and readable:
- "SELECT p.name, c.phone FROM Person p, Contact c WHERE (p.id = 999) AND (c.personId = p.id)",
  with "Quill normalizes the quotation and translates the monadic joins to applicative joins,
  generating a database-friendly query that avoids nested queries." (WQ)
- aliases: "when you use named-variables in your comprehension, Quill does its best to honor
  them in the query"; with `case` patterns, "Quill can't help you with the variables names
  either!" (`x01`, `x11`).
The user steers it through the query's shape, `.nested`, dialect and naming strategy, not by
editing SQL. Where nesting does appear:
- `infix`: "Queries that contain `infix` will generally not be flattened since it is not
  assumed that the contents of the infix are a pure function." and "Produces too many layers
  of nesting!" for two UDF maps; `.pure` flattens it to "SELECT e.id,
  SOME_OTHER_UDF(SOME_UDF(e.id)) FROM Data e WHERE SOME_UDF(e.id) <= 10 AND ..." (EXT).
- raw queries: "Note that in this case the result query is nested. It's required since Quill
  is not aware of a query tree and cannot safely unnest it." (EXT)
- unions print a wrapping `SELECT x.name, ... FROM ((...) UNION (...)) x` (WQ).
- The changelog records repeated work here: "Option to Disable Nested Subexpansion" (PR 2383),
  "Fixing Correlated Subquery Issues" (PR 2489), "Infixes are now not treated as pure
  functions by default. This means wherever they are used, nested queries may be created."
  (https://zio.dev/zio-quill/changelog/)
NOT VERIFIED: a specific issue complaining of unexpected nested subqueries in plain queries.

**g. Dropping to hand-written SQL.** `infix`, spelled `sql"..."` in current docs (`qsql"..."`
with doobie). EXT: "Infix is a very flexible mechanism to use non-supported features without
having to use plain queries in the target language. It allows the insertion of arbitrary
strings within quotations."
- fragment: `sql"$q FOR UPDATE".as[Query[T]]`; function: `sql"MY_FUNCTION($i)".as[Int]`.
- whole query: `sql"""SELECT id, name FROM my_entity WHERE id = $id""".as[Query[(Int,
  String)]]` → "SELECT x._1, x._2 FROM (SELECT id AS "_1", name AS "_2" FROM my_entity WHERE
  id = 1) x".
- run-time strings: "Infix supports runtime string values through the `#$` prefix."
Lost: the claimed type in `.as[...]` is taken on trust; flattening (above); boolean handling
needs care ("use sql"...".asCondition so that Quill understands that the boolean is an
expression"); and with `#$`, or the dynamic API's string arguments, injection safety: "these
methods could be a vector for SQL injection" (WQ "Dynamic query API"). SLICK presents this as
an advantage: "Quill's `infix` mechanism solves this problem by allowing the user to insert
arbitrary SQL within quotations at any position."

**h. Testing without a database.** Mirror contexts. CTX: "Quill provides a mirror context for
testing purposes. Instead of running the query, the mirror context returns a structure with
the information that would be used to run the query." Three: "`zio.quill.MirrorContext`:
Mirrors the quotation AST", "`zio.quill.SqlMirrorContext`: Mirrors the SQL query",
"`zio.quill.CassandraMirrorContext`". The docs themselves run on one: `val ctx = new
SqlMirrorContext(MirrorSqlDialect, Literal)`. Any real context can also print: "The
`translate` method is used to convert a Quill query into a string which can then be printed.
`val str = ctx.translate(query[Person])` ... `// SELECT x.id, x.name, x.age FROM Person x`"
(WQ "Printing Queries"). ProtoQuill ZIO adds `ctx.getLastExecutedQuery()` (PQ). This checks
the SQL text, not that it is valid for a schema; the project's own database tests use Docker
databases (PR 3525: "Locally against the Docker databases").

**i. Transactions and effects in types.** It depends on the context; the query type carries no
effect, the `run` result does.
- blocking JDBC: `run` returns the value; `ctx.transaction { ... }` over a thread-local
  connection ("For transactions, the JDBC connection is kept in a thread-local variable", CTX).
- ZIO: "the result of a `run` call is `ZIO[DataSource, SQLException, T]`"; aliases "`QIO[T]`
  i.e. Quill-IO" and "`QCIO[T]` ... for `ZIO[Connection, SQLException, T]`". With the newer
  service style: `def getPeople: ZIO[Any, SQLException, List[Person]] = run(query[Person])`
  (getting-started.md). Transactions "without needing thread-local storage or similar because
  they propagate the resource dependency in the ZIO effect itself". Signatures differ by line:
  Scala 2 `def transaction[R <: DataSource, A](op: ZIO[R, Throwable, A]): ZIO[R, Throwable,
  A]`; Scala 3 `def transaction[R <: DataSource, E, A](op: ZIO[R, E, A]): ZIO[R, E |
  SQLException, A]` (`quill-jdbc-zio/src/main/scala-{2,3}/zio/quill/context/qzio/ZioJdbcContext.scala`).
- doobie: "You can use quill quotes to construct `ConnectionIO` programs. Quill provides
  statement construction and type mapping, and doobie takes care of statement execution."
  (`override type Result[A] = ConnectionIO[A]`); the transaction is doobie's `.transact(xa)`.
- Quill's own IO monad (Scala 2): "Quill provides an IO monad that allows the user to express
  multiple computations and execute them separately"; `ctx.runIO(...)`, `performIO(a)`,
  `performIO(a.transactional)`. Effect tracking: "The IO monad tracks the effects that a
  computation performs in its second type parameter: `val a: IO[ctx.RunQueryResult[Person],
  Effect.Write with Effect.Read] = ...`" and "This mechanism is useful to limit the kind of
  operations that can be performed." ProtoQuill's Beta-1 list put "IO Monad" under "Currently
  Not Supported" (https://contributors.scala-lang.org/t/protoquill-beta-1-is-out/5121); NOT
  VERIFIED whether it is supported now (two Scala 3 source files mention `runIO`/`performIO`).
- Finagle contexts use a `Local` (CTX). Monix, Lagom, jasync and Scala.js modules have been
  removed over time (PR 2866 title; issue 2881).

**j. Error messages and compile times.**
- The docs admit the cost in their first sentence: "Quill will probably make the slow scala
  compiler even slower, since a lot of additional `Parsing`, `Typechecking`, `Implicit
  resolution` works introduced to expand a Query." (PERF). Advice: `-Yprofile-trace`, split
  modules, "Define decoder/encoder directly instead of `MappedEncoding`", "Share `QueryMeta`
  instance" ("`QueryMeta` generation requires `Decoder` resolution, tree generation,
  typechecking, etc which can be very slow."), with the trap "Instance type must not be
  specified here, otherwise it will become dynamic query."
- Scala 2 users: "At present, our project takes a little over two minutes to compile on a
  reasonable desktop computer, and between five and six minutes on our CI server ... Of that
  compilation time, most of the time is taken by Quill." (32 tables, 134 SELECTs; one query
  "takes a little under two seconds to compile"); removing implicit `MappedEncoding`s gave "a
  ~30% reduction in compile time" (https://github.com/zio/zio-quill/issues/2807, 2023).
  "We have invested quite a lot of time to migrate from Doobie to pure Quill queries and now
  the compilation times are really slow." and a maintainer: "Lots of people are suffering from
  these compilation times." (issue 2737, open since Apr 2023, and issue 2807).
- Scala 3: "I have a repository `DocumentMetaRepoImpl` with quill queries which compile a very
  slowly (2 min 49 sec)" and "There is not a optimization like Scala 2 quill via `QueryMeta`"
  (https://github.com/zio/zio-protoquill/issues/619, 2025). The fix: "For a 10-field case
  class, the pipeline issued ~30 implicit searches; for 20 fields, ~60. Each search is
  expensive in Scala 3's macro system, making this the primary compilation bottleneck" and
  "The existing caches (`encodeableCache` and `quatCache`) were defined but completely
  bypassed" (PR 720, merged Feb 2026, released in 4.9.0). Measured by a user: `sbt "clean;
  testFull"` 412 s on 4.8.6 against 281 s on master, "113 files with `ctx.run()` call sites
  across 14 sbt modules" (issue 783); the fork author reports 166 s → about 60 s.
- Error messages: the Scala 2 parser's catch-all is `Tree '$tree' can't be parsed to
  '${ct.runtimeClass.getSimpleName}'` (`quill-core/src/main/scala/zio/quill/quotation/Parsing.scala`,
  line 42), the message in issue titles such as "Tree can't be parsed to 'Ast' when using
  equals method" (https://github.com/zio/zio-quill/issues/321, 2016). Others seen: "recursive
  value io needs type" (WQ: "Avoid using the variable name `io` since it conflicts with
  Quill's package"; written before the rename), a failed static translation reported as
  "Query compilation failed due to: ... Error Stack:" (`ContextMacro.scala`), and ProtoQuill's
  "Questionable row-class found." warning (issue 360). NOT VERIFIED: any systematic study of
  error quality.

**k. What users and authors say they would do differently.**
- Ioffe, design post for the Scala 3 rewrite, 26 Feb 2020
  (https://contributors.scala-lang.org/t/quill-dotty-update/4080):
  - "Whitebox macros are no longer needed because Dotty's 'inline' construct provides the
    feature set we need. ... This will allow us to have type-annotations on variables holding
    Quill Quotes (these will typically be 'inline def')."
  - "Quoted is now a case-class and Quotation is static. De-coupling it from a specific
    context removes the need for the annoying cake patterns that are needed today. Based on my
    conversations with @fwbrasil and @lihaoyi this will significantly increase Quill
    useability."
  - "Instead of manually constructing an object-encoding lattice via ValueComputation, Dotty's
    Typeclass-Derivation is used."
  - "Scala 2 macros are very deeply embedded into Quill and at this point, it would be
    impossible to move them out without causing major disruption to Quill's external API".
  - "Scala 3 macros are substantially better behaved then Scala 2 macros".
  The README repeats the context point: "In Scala2-Quill Dependent Contexts were demonstrated
  as a typical example of the limitations of working with Quoted blocks. In ProtoQuill these
  work as expected since there are no path dependant types in the ProtoQuill output." It also
  calls the Scala 2 extension trick "a hacky use of implicit classes".
- Ioffe's ExoQuery (Kotlin), README "In the Nuts and Bolts"
  (https://github.com/ExoQuery/ExoQuery/blob/main/README.md): "ExoQuery is based on my
  learnings from the Quill Language Integrated Query library that I have maintained for the
  better part of a decade." Named precedents: "Flavio Brasil's Seminal Library Monadless and
  my successor to it ZIO Direct", Wadler's talk and the QDSL paper. What changed in shape: "it
  is fundamentally monadic, just like Microsoft LINQ. The construct `capture.select` bundles
  the sequence of linear variable assignments until a nesting of flatMaps is created." and
  "the `from()` and `join()` functions are actually customized variations of the monadic bind,
  embedded into a direct-style syntactic sugar" (so `val p = from(people)` replaces the `for`
  comprehension). It is a compiler plugin, with dynamic queries marked explicitly
  (`@SqlDynamic`) and their cost stated: "their cost can be in the order of milliseconds
  (whereas non-dynamic queries have zero runtime cost since they are created inside the
  compiler)" and "You will not see dynamic-queries in the SQL log output". The launch post
  ("Why We Built ExoQuery", 20 Oct 2025, https://exoquery.com/blog/why-we-built-exoquery)
  argues against typed builders ("Every DSL is its own language. `eq` instead of `==`.") but
  does not mention Quill. NOT VERIFIED: a text where Ioffe lists what he changed from Quill
  and why; the README sentence above is the only direct statement I found.
- Flavio Brasil: NOT VERIFIED. Two searches found no retrospective, post or talk transcript by
  him on Quill's design. The docs list talks I could not read as text: "ScalaDays Berlin 2016 -
  Scylla, Charybdis, and the mystery of Quill" and "Functional Scala 2020 - Quill, Dotty, And
  The Awesome Power of 'Inline'" (docs/additional-resources.md).
- Users: the compile-time complaints in j.; the fork in section 0; and removal on short
  notice: "3 weeks from "giving notice" by raising a GitHub issue to removing the feature is
  quite a short time." (issue 2881).

## 4. The papers behind it

Correction to the brief: "Everything Old Is New Again: Quoted Domain-Specific Languages" is by
Shayan Najd, Sam Lindley, Josef Svenningsson and Philip Wadler (PEPM'16, January 2016;
https://homepages.inf.ed.ac.uk/wadler/papers/qdsl/qdsl.pdf). Cheney, Lindley and Wadler wrote
"A Practical Theory of Language-Integrated Query" (ICFP '13;
https://homepages.inf.ed.ac.uk/slindley/papers/practical-theory-of-linq.pdf). Quill cites both,
plus "The Flatter, the Better": "The project was created having Philip Wadler's talk "A
practical theory of language-integrated query" as its initial inspiration." (README)

- QDSL paper, abstract: "QDSLs reuse facilities provided for the host language, since host and
  quoted terms share the same syntax, type system, and normalisation rules. QDSL terms are
  normalised to a canonical form, inspired by the subformula principle, which guarantees that
  one can use higher-order types in the source while guaranteeing first-order types in the
  target". Its own test case is Feldspar, not SQL.
- LINQ paper, abstract: "Our technique supports join queries, abstraction over values and
  predicates, composition of queries, dynamic generation of queries, and queries with nested
  intermediate data. Higher-order features prove useful even for constructing first-order
  queries. We prove a theorem characterising when a host query is guaranteed to generate a
  single SQL query."
- The guarantee: "the Scylla and Charybdis theorem: Every quoted term of flat type can be
  normalised to a term that is isomorphic to a single SQL query." Aim: "We require that each
  query in the host language generate exactly one SQL query." and "We particularly want to
  avoid a query avalanche".
- Its conditions: "the return type must be a flat relation type, that is, a list of records
  with fields of scalar type", "the expression must not contain operations that cannot be
  converted to SQL, such as recursion", and "we restrict our attention to queries built from
  sequence comprehensions, emptiness tests, and sequence union."
- Quill's own statement of how far the theory reaches (SLICK, "Normalization"): "Quill's
  normalization engine is based on the rules introduced by the paper "A practical theory of
  language-integrated query". They ensure that, given some fulfilled requirements, the
  normalization will always succeed. Quill verifies these requirements at compile-time.
  Unfortunately, the paper doesn't cover all SQL features supported by Quill. Some additional
  transformations were added to the normalization engine for this reason."
  So the one-query, no-N+1 property holds by construction (one `run` is one statement), but
  grouping, sorting, limits, outer joins and `infix` are outside the proved fragment, which is
  where the nesting and the run-time failures noted in c. and f. come from.

## 5. Not verified (collected)

1. Scala 2 Quill 4.8.6 on Maven Central (only the GitHub tag, 17 Jul 2025, was confirmed).
2. Whether ProtoQuill 4.9.0's jars use package `zio.quill` or `io.getquill`.
3. Any statement by Ioffe or Brasil about Quill's future; the "kyo-sql" remark is a third
   party's.
4. A Brasil retrospective; talk contents (videos only).
5. An Ioffe text listing ExoQuery's changes from Quill with reasons.
6. That a unique-key clash without `onConflict*` surfaces as a thrown `SQLException` in the
   blocking JDBC context (inferred from code and the ZIO error type, not stated in docs).
7. How Scala 2 probing avoids changing database state; that ProtoQuill has no probing (code
   reading only).
8. ProtoQuill support for the IO monad today.
9. GitHub issues about unexpected nested subqueries in ordinary queries, and about confusing
   errors beyond the titles cited (the GitHub search API rate limit cut this short).
10. None of my adapted snippets were compiled; `count(e.id)` in `groupByMap`, `Ord.desc` on an
    `Instant`, and `Instant` encoders are the likeliest to need adjusting.
