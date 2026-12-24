# ScalaSql (com-lihaoyi/scalasql): notes

Read on 24 Dec 2026. Sources: a clone of https://github.com/com-lihaoyi/scalasql at tag `0.3.2` (commit `074f1734`, 3 Sep 2026; `git log -1`), the author's announcement post, the SimpleTable post, and GitHub issues/discussions through `gh`. File URLs below are `https://github.com/com-lihaoyi/scalasql/blob/0.3.2/<path>`; I abbreviate them as `[repo]/<path>`. Quotes are copied from the files, not from memory. Typos inside quotes are the originals'.

## Facts

- **Version**: 0.3.2, released 3 Sep 2026 (GitHub release `0.3.2 Latest 2026-09-03T16:34:53Z`; Maven Central `com/lihaoyi/scalasql_3/maven-metadata.xml`: `<release>0.3.2</release>`, `lastUpdated 20260903164535`). Earlier: 0.3.1 30 Apr 2026, 0.3.0 4 Feb 2026, 0.2.7 26 Dec 2025. The README's own install line and changelog still stop at 0.3.0/0.3.1 (`[repo]/readme.md`). 0.3.2's one commit over 0.3.1's line of work: "Add scalasql-zio module: ZIO interop layer (#121)".
- **First commit** 1 Oct 2023; announced 15 Jan 2024; 910 commits; 257 stars, 27 open issues (GitHub API, 24 Dec 2026).
- **Scala 3 only now.** README: "ScalaSql supports Scala >=3.6.2"; SimpleTable needs "Scala versions >=3.7.0 supporting named tuples". Changelog 0.3.1: "Deprecate scala 2 [#111](https://github.com/com-lihaoyi/scalasql/pull/111)"; that commit (27 Apr 2026) deleted `scalasql/query/src-2/TableMacro.scala` (125 lines) and moved the Scala 3 macro to `src/`. `build.mill`: `val scala3 = "3.6.2"`, `val scala3Simple = "3.7.0"`. Parts of the docs are stale: tutorial still says "`Table` (available for Scala 2.13+)"; design.md still says "ScalaSql shares the vast majority of its logic between Scala 2 and Scala 3".
- **Scala 3 history**: launched Scala 2.13 only ("at time of writing Scala 3 support is still a work in progress", post, 15 Jan 2024); Scala 3 arrived in 0.1.3 via PR #11 (25 May 2024, by Matt Dziuban, a "1000USD Bounty" issue #2), which rewrote only the `Table.Metadata` macro with `scala.quoted` and had to work around compiler crashes (scala/scala3#19493, #19436) when summoning `TypeMapper`s from an imported dialect.
- **Databases**: "ScalaSql supports database connections to PostgreSQL, MySQL, Sqlite, MSSql and H2 databases." (README). MS SQL arrived in 0.2.1 (another bounty, issue #17).
- **Maintainership** (discussion #109, 21 Apr 2026, lihaoyi): "would you guys be up for taking up commit access to the scalasql repo? I expect you probably use it a lot more heavily than I do at this point, and I don't want to be the bottleneck holding back development unnecessarily."
- **Size**: 8,106 lines of non-test Scala across `core`, `operations`, `query`, `scalasql` (dialects), `simple`, `zio` (`wc -l`, tag 0.3.2).
- **Self-description** (README): "ScalaSql is a Scala ORM library that allows type-safe low-boilerplate querying of SQL databases, using "standard" Scala collections operations running against typed `Table` descriptions." and "ScalaSql is a relatively new library, so please try it out, but be aware you may hit bugs or missing features!"

## The six tasks

The snippets below were **compiled and run by me** (scala-cli, Scala 3.7.1, scalasql 0.3.2, sqlite-jdbc 3.43.0.0, in-memory SQLite) unless marked otherwise; see "Compiled run" at the end for the SQL it printed. They are adaptations of the doc examples cited at each one. Schema:

```scala
import scalasql.*, SqliteDialect.*
import java.time.LocalDateTime

case class Courier[T[_]](id: T[Int], name: T[String])
object Courier extends Table[Courier]

case class Parcel[T[_]](
    id: T[Int],
    trackingCode: T[String],          // column tracking_code (default camelToSnake name mapper)
    courierId: T[Option[Int]],        // nullable FK
    weightGrams: T[Int],
    createdAt: T[LocalDateTime]
)
object Parcel extends Table[Parcel]

case class Event[T[_]](id: T[Int], parcelId: T[Int], kind: T[String], at: T[LocalDateTime])
object Event extends Table[Event]
```

Original it is adapted from (README): `case class City[T[_]](id: T[Int], name: T[String], countryCode: T[String], district: T[String], population: T[Long])` / `object City extends Table[City]`. Nothing in the case class says which column is the primary key, unique, or a foreign key: only names, types and nullability are declared.

1. **Row by id.** Adapted from tutorial "Filtering" (`[repo]/docs/tutorial.md`): original `val query = City.select.filter(_.id === 3208).single`, documented SQL `SELECT city0.id AS id, ... FROM city city0 WHERE (city0.id = ?)`.
   ```scala
   val p: Parcel[Sc] = db.run(Parcel.select.filter(_.id === 1).single)
   ```
   `.single`: "causes `db.run` to return a `City[Sc]` rather than `Seq[City[Sc]]`, and throw an exception if zero or multiple rows are returned by the query." There is no Option-returning variant in core: `// TODO  // def headOption: Query.Single[Option[R]] = take(1).single` (`[repo]/scalasql/query/src/Select.scala`), open issue #33 "Add support for .single returing an Option[R]" (15 Sep 2024); the usual idiom is `db.run(q).headOption` on the Seq.

2. **Filtered, ordered, limited.** Adapted from tutorial "Sort/Drop/Take": original `City.select.sortBy(_.population).desc.drop(5).take(5).map(c => (c.name, c.population))`, SQL `SELECT city0.name AS res_0, city0.population AS res_1 FROM city city0 ORDER BY res_1 DESC LIMIT ? OFFSET ?`.
   ```scala
   val ps: Seq[Parcel[Sc]] =
     db.run(Parcel.select.filter(_.weightGrams > 500).sortBy(_.createdAt).desc.take(10))
   ```

3. **Inner and left join.** Adapted from reference "Join.leftJoin" / "Join.leftJoinMap" (`[repo]/docs/reference.md`): original ``Buyer.select.leftJoin(ShippingInfo)(_.id `=` _.buyerId)`` and `.map { case (b, si) => (b.name, si.map(_.shippingDate)) }`.
   ```scala
   val inner: Seq[(Parcel[Sc], Courier[Sc])] =
     db.run(Parcel.select.join(Courier)(_.courierId === _.id))

   val q: scalasql.query.Select[(Parcel[Expr], scalasql.core.JoinNullable[Courier[Expr]]), (Parcel[Sc], Option[Courier[Sc]])] =
     Parcel.select.leftJoin(Courier)(_.courierId === _.id)
   val left: Seq[(Parcel[Sc], Option[Courier[Sc]])] = db.run(q)
   val names: Seq[(String, Option[String])] =
     db.run(q.map { case (p, c) => (p.trackingCode, c.map(_.name)) })
   ```
   **Type of the nullable side**: inside the query `JoinNullable[Courier[Expr]]`; in the result `Option[Courier[Sc]]`. Signature (`Select.scala`): `def leftJoin[Q2, R2](other: Joinable[Q2, R2])(on: (Q, Q2) => Expr[Boolean])(implicit joinQr: Queryable.Row[Q2, R2]): Select[(Q, JoinNullable[Q2]), (R, Option[R2])]`. Reference: "`.leftJoin`s return a `JoinNullable[Q]` for the right hand entry. This is similar to `Option[Q]` in Scala, supports a similar set of operations (e.g. `.map`), and becomes an `Option[Q]` after the query is executed"; "`JoinNullable[Expr[T]]`s can be implicitly used as `Expr[Option[T]]`s"; "You can use the `.isEmpty` method on `JoinNullable[T]` to check whether a joined table is `NULL`, by specifying a specific non-nullable column to test against." (`si.nonEmpty(_.id)` → `(shipping_info1.id IS NOT NULL)`). The whole interface is 4 methods: `get`, `isEmpty(f)`, `nonEmpty(f)`, `map` (`[repo]/scalasql/core/src/JoinNullable.scala`); `get` hands back the un-nullable `Q` unchecked. On reading, a row whose joined columns are all NULL becomes `None` (`Queryable.ResultSetIterator.consumeNulls`, `core/src/Queryable.scala`). Also in for-comprehension form (reference "FlatJoin.leftJoin"): ``for { b <- Buyer.select; si <- ShippingInfo.leftJoin(_.buyerId `=` b.id) } yield (b.name, si.map(_.shippingDate))``. Right and full outer joins put the `JoinNullable` on the other/both sides (cheat sheet: `Seq[(Option[Foo[Id]], Option[Bar[Id]])]` for `outerJoin`).

4. **Group-by with aggregate.** Adapted from reference "Select.groupBy.simple": original `Purchase.select.groupBy(_.productId)(_.sumBy(_.total))`, SQL `SELECT purchase0.product_id AS res_0, SUM(purchase0.total) AS res_1 FROM purchase purchase0 GROUP BY purchase0.product_id`.
   ```scala
   val counts: Seq[(Int, Int)] = db.run(Event.select.groupBy(_.parcelId)(_.size))
   ```
   "Unlike the normal `.groupBy` provided by `scala.Seq`, ScalaSql's `.groupBy` requires you to pass an aggregate as a second parameter, mirroring the SQL requirement that any column not part of the `GROUP BY` clause has to be in an aggregate." "`.filter` calls following a `.groupBy` are automatically translated to SQL `HAVING` clauses".

5. **Insert that may clash with the unique key.** Adapted from reference "OnConflict.ignore": original `Buyer.insert.columns(_.name := "test buyer", _.dateOfBirth := ..., _.id := 1) .onConflictIgnore(_.id)`, SQL `INSERT INTO buyer (name, date_of_birth, id) VALUES (?, ?, ?) ON CONFLICT (id) DO NOTHING`, result `0`.
   ```scala
   val inserted: Int = db.run(
     Parcel.insert
       .columns(_.trackingCode := "A1", _.courierId := Option.empty[Int],
                _.weightGrams := 10, _.createdAt := now)
       .onConflictIgnore(_.trackingCode)
   )   // 0 when the code exists, 1 when inserted
   ```
   How a clash is seen: (a) with `onConflictIgnore` it is the affected-row count (0), or an empty `Seq` with `.returning(...)` (reference "OnConflict.ignore.returningEmpty": `Seq.empty[String]`); (b) `onConflictUpdate(_.id)(_.name := "TEST BUYER CONFLICT")` → `... ON CONFLICT (id) DO UPDATE SET name = ?`; (c) with neither, the JDBC driver's exception propagates untyped: the library's own test is `test("conflict") - assertThrows[Exception] { ... _.id := 1 // This should cause a primary key conflict ... }` (`[repo]/scalasql/test/src/query/InsertTests.scala`). No `Either`. Per-database limits: "Note that H2 and HsqlExpr do not support `onConflictIgnore` and `onConflictUpdate`, while MySql only supports `onConflictUpdate` but not `onConflictIgnore`." This is enforced by types: the methods come from `OnConflictOps`, which only some dialects mix in (the test trait is `this: OnConflictOps & ReturningDialect =>`). The conflict column is checked to be a column of the table but not to be a unique one. Open: #72 "Support ON CONFLICT DO UPDATE ... EXCLUDED" (5 Mar 2025), #114 "onConflictUpdate with no update assignments emits invalid SQL", #88 "onConflictIgnore() with an empty set of fields generates invalid SQL".

6. **Partial update plus insert in one transaction.** Adapted from tutorial "Updates" and "Transactions": original `City.update(_.countryCode === "SGP").set(_.population := 0, _.district := "UNKNOWN")` → `UPDATE city SET population = ?, district = ? WHERE (city.countrycode = ?)`, and `dbClient.transaction { implicit db => db.run(City.delete(_.countryCode === "SGP")) ... }`.
   ```scala
   dbClient.transaction { db =>
     val n: Int = db.run(Parcel.update(_.id === 1).set(_.weightGrams := 750))
     db.run(Event.insert.columns(_.parcelId := 1, _.kind := "reweighed", _.at := now))
   }
   ```
   "This transaction is opened when `.transaction` begins, is commited when `.transaction` terminates successfully, and is rolled back if `.transaction` terminates with an error." Also `db.rollback()` and `db.savepoint { sp => ... sp.rollback() }`. "The filter predicate to `.update` is mandatory, to avoid performing updates across an entire database table accidentally" (`_ => true` for all rows).

## a. Table declaration; what is written twice

One case class, written once, plus a one-line companion. Tutorial: "Declare your case class with a type parameter `T[_]`, which is used to wrap the type of each field. This allows us to re-use the same case class to represent both database values (when `T` is `scalasql.Expr`) as well as Scala values (when `T` is `scalasql.Sc`)."

Design goal 4 (`[repo]/docs/design.md`): "**Minimal boilerplate**: both at table definition-site and at query-site. We should not need to duplicate case class field definitions 3-5 times in order to define our table schema." Post (https://www.lihaoyi.com/post/ScalaSqlaNewSQLDatabaseQueryLibraryforthecomlihaoyiScalaEcosystem.html, 15 Jan 2024): "In general, any "lifted" DSL has this issue, not just SLICK: the "lifted" case classes with fields lifted into Rep[T] or Expr[T] are different from the "vanilla" case classes with vanilla fields. This means you have to define your schema 2-3 times to accommodate both flavors. Quill solves this by having a "direct" style without lifting, though that comes with its own issues described earlier. By using higher-kinded case classes to model rows, ScalaSql is able to avoid the boilerplate of SLICK's lifted case class definitions, while also avoiding the confusion around Quill's direct-style use of vanilla case classes in queries. The only cost is a small amount of boilerplate defining each case class with a T[_] higher-kinded type parameter." And: "While many database libraries, SLICK included, allow you to set up code generation pipelines to generate this boilerplate for you, ScalaSql instead makes the code simple enough you don't need codegen in the first place."

What is still written twice: **the database schema itself.** The DDL lives elsewhere (the tutorial loads `world-schema.sql` with `db.updateRaw`); the case class repeats column names, types and nullability by hand. No codegen from a database exists in the repo, and DDL is a non-goal (see e).

Names: table name is the companion object's name (`sourcecode.Name`) through `Config.tableNameMapper`, columns the field names through `columnNameMapper`; default `camelToSnake`; overrides `override def tableName`, `tableColumnNameOverride`, `schemaName`, `escape`. Nested case classes flatten into the parent's columns (reference "DataTypes.enclosing").

What `T` is instantiated to (all three in `[repo]/scalasql/query/src/Table.scala`, `TableOps.scala`, `[repo]/scalasql/src/package.scala`):
- `Parcel[Expr]`: inside `select`/`filter`/`map`/`join` lambdas; fields are `Expr[Int]` etc.
- `Parcel[Sc]`: results and `insert.values` arguments. `type Sc[T] = T`, so fields are plain values ("`Sc` is `scalasql.Sc`, short for the "Scala" type ... The `[Sc]` type parameter must be provided explicitly whenever creating, type-annotating, or otherwise working with these `City` values."). Older docs call it `Id` (design.md: "`CaseClass[Expr]` -> `CaseClass[Id]`"; cheat sheet `Seq[Foo[Id]]`).
- `Parcel[Column]`: in `insert.columns`, `update(...)`, `.set`, `delete`, `onConflict*` lambdas. `class Column[T](tableRef: TableRef, val name: String)(implicit val mappedType: TypeMapper[T]) extends Expr[T] { def :=(v: Expr[T]) = Column.Assignment(this, v) ... }`: "A variant of [[Expr]] representing a raw table column; allows assignment in updates and inserts". So only real columns can be assigned, and `:=` forces the value's type to the column's.

**SimpleTable (Scala 3.7+, separate artifact `scalasql-simple`, 0.1.20 of 28 May 2025; renamed from `scalasql-namedtuples` in 0.2.7).** A plain `case class City(id: Int, ...)` with `object City extends SimpleTable[City]`. Written by Jamie Thompson; post "Making ScalaSql boring again (with interesting new internals)", 31 May 2025, https://bishabosha.github.io/articles/scalasql-simpletable.html: "The problem, wearing my end-user hat, is that T[_] for every field is a lot of boilerplate to write (ignoring LLM enhanced workflows), and also might be awkward to explain such a type parameter to a programming newbie, or perhaps even an experienced Java developer". "Within queries the City class is no longer used. Instead a new Record class handles wrapping the fields of City. ... it has the type Record[City, Expr]." "Record[C, T] is a type safe structural type. It has a Fields member type that is a named tuple ... Fields is derived from the C type parameter with NamedTuple.From[C], making it 1:1 with the class definition and doesnt need macros to create." "Concretely, Record is a wrapper of an array, with a phantom C type parameter ... extending scala.Selectable ... Its selectDynamic method is inline, reducing to a random access on an array." Source (`[repo]/scalasql/simple/src/SimpleTable.scala`): `class SimpleTable[C](...) extends Table[[T[_]] =>> SimpleTable.MapOver[C, T]]` with `type MapOver[C, T[_]] = T[Internal.Tombstone.type] match { case Internal.Tombstone.type => C // T is `Sc` ; case _ => Record[C, T] }`. So it is the same machinery with the higher-kinded type hidden behind a match type. Costs: "So here is the small compromise - The definition of the nestable class has to opt-in by extending SimpleTable.Nested"; queries can return named tuples (`.map(c => (name = c.name, pop = c.population))`); see j for its error messages.

## b. How a column becomes a typed value

Higher-kinded record plus one small macro for metadata; no quoting of user code. The only macro is `Table.Metadata` (`[repo]/scalasql/query/src/TableMacros.scala`, 160 lines, `inline given initTableMetadata[V[_[_]] <: Product]: Table.Metadata[V] = ${ TableMacros.applyImpl[V] }`). It reads the case class's primary constructor and generates four functions: `queryables` (a `Queryable.Row[t2, t]` per field, summoned inline), `walkLabels0` (field names), `queryable` (a `TableQueryable` with `walkExprs` over `V[Expr]`, `construct0` building `V[Sc]` from a `ResultSetIterator`, `deconstruct0` turning `V[Sc]` into `V[Expr]`), and `vExpr0` (building `V[Column]` with `new Column[t](tableRef, Table.columnNameOverride(tableRef.value)(name))(using summonInline[TypeMapper[t]])`). A field whose type has no `TypeMapper` fails at the `object X extends Table[X]` line. Everything after that is ordinary method calls on values.

`Expr[T]` (`[repo]/scalasql/core/src/Expr.scala`): "A single "value" in your SQL query that can be mapped to and from a Scala value of a particular type [[T]]"; a trait with one abstract method `protected def renderToSql0(implicit ctx: Context): SqlStr`. Design: "`Expr[T]` is a type with no built-in members, as its operations depend on entirely what `T` is: `Expr[Int]` allows arithmetic, `Expr[String]` allows string operations, and so on. All of these `Expr[T]` operations are thus provided as extension methods that are imported with the SQL dialect and apply depending on the type `T`." Scala values are lifted implicitly: "Lifting of Scala values into your ScalaSql queries is dependent on there being an implicit `scalasql.TypeMapper[T]` in scope" (`implicit def apply[T](x: T)(implicit conv: T => SqlStr.Interp): Expr[T]`), always as a `?` parameter. `Expr#toString` and `Expr#equals` throw on purpose ("Expr#equals is not defined. Use Expr#exprIdentity for your equality checks"), hence `===`.

`TypeMapper[T]`: "A mapping between a Scala type [[T]] and a JDBC type, defined by it's [[jdbcType]], [[castTypeString]], and [[get]] and [[put]] operations." Custom: implement it or `TypeMapper[Int].bimap[CityId2](city => city.value, int => CityId2(int))`.

`Queryable[Q, R]` (`[repo]/scalasql/core/src/Queryable.scala`): "Typeclass to indicate that we are able to evaluate a query of type [[Q]] to return a result of type [[R]]". Design: "The entire ScalaSql codebase is built around the `Queryable[Q, R]` typeclass: `Q` -> `R` given `Queryable[Q, R]`; `Query[Q_row]` -> `R_row`; `Q_row` -> `R_row` given `Queryable.Row[Q_row, R_row]`; `TupleN[Q_row1, ...]` -> `TupleN[R_row1, ...]`; `CaseClass[Expr]` -> `CaseClass[Id]`; `Expr[T]` -> `T`". Why a typeclass: "1. We do not control some of the types that can be queryable: `TupleN` and `CaseClass` are "vanilla" types ... 2. We need to control the return type: the mapping from `Q` to `R` is somewhat arbitrary". `db.run[Q, R](query: Q)(implicit qr: Queryable[Q, R], ...): R`. `Queryable.Row` is the single-row subset: "`Select[Select[Int]]` is invalid because although there is a `Queryable[Select[Q]]` available, there is no `Queryable.Row[Select[Q]]`, as `Select[Q]` returns multiple rows".

## c. The query's type; composition

`trait Select[Q, R]` (`[repo]/scalasql/query/src/Select.scala`): `Q` is the row as expressions (`Parcel[Expr]`, a tuple, an `Expr[T]`), `R` what comes back (`Parcel[Sc]`); it extends `Query[Seq[R]]`. Others: `Query.Single[R]` (`.single`, `.head`), `Aggregate[E, V]`, `Update[Q, R]`, `Insert[V, R]`, `InsertColumns`, `Delete[Q]`, `Returning`, `OnConflict[Q, R]`. Queries are immutable values; nothing runs until `db.run`. My compiled examples: `def heavy(p: Parcel[Expr]): Expr[Boolean] = p.weightGrams > 500` and `def heavyParcels: scalasql.query.Select[Parcel[Expr], Parcel[Sc]] = Parcel.select.filter(heavy)`, then used inside another query with `.contains`.

Tutorial "Subqueries": "ScalaSql in general allows you to use SQL Subqueries anywhere you would use a table. e.g. you can pass a Subquery to `.join`"; "Some operations automatically generate subqueries where necessary, e.g. performing a `.join` after you have done a `.take`"; "You can force a subquery using `.subquery`". A select as a predicate: `s.contains(a)` → `a IN s`, `s.nonEmpty` → `EXISTS s`, `.toExpr` for a one-row one-column select; `db.values(Seq(...))`; `WITH` (CTE), window functions (`db.rank().over.partitionBy(p.shippingInfoId).sortBy(p.total).asc`), `filterIf`/`filterOpt` for optional filters (0.1.17). Joins also as `for` comprehensions over `Table.join(...)`.

The design is deliberately class-based (design.md): "Unlike `Queryable[Q, R]`,`Query[Q_row]` and `Expr[T]` are open class hierarchies. This is done intentionally to allow users to easily `override` portions of this logic at runtime: e.g. MySql has a different syntax for `UPDATE`/`JOIN` commands than most other databases, and it can easily subclass `scalasql.query.Update` and override `toSqlQuery`." Post: "ScalaSql queries are just a bunch of bog-standard OO-style objects."

Known composition hole: issue #4 "flatMap is unsafe" (Katrix, 31 Jan 2024; closed): a `flatMap` body that is not a plain join renders invalid SQL; lihaoyi: "Going to call this a known limitation. For postgres you can use `.crossJoinLateral`, for other databases they just don't support this kind of subquery in a join".

## d. NULL

Tutorial "Nullable Columns": "Nullable SQL columns are modeled via `T[Option[V]]` fields in your `case class`, meaning `Expr[Option[V]]` in your query and meaning `Sc[Option[V]]` (or just meaning `Option[V]`) in the returned data. `Expr[Option[V]]` supports a similar set of operations as `Option[V]`: `isDefined`, `isEmpty`, `map`, `flatMap`, `get`, `orElse`, etc., but returning `Expr[V]`s rather than plain `V`s."

Two equalities, both offered: "ScalaSQL supports two different kinds of equality: `a === b`, `a !== b` (Scala equality); ``a `=` b``, `a <> b` (SQL equality) ... Most of the time these two things are the same, except when `a` or `b` are nullable. In that case: SQL equality follows SQL rules that `NULL = anything` is always `false`, and `NULL <> anything` is also always false. Scala equality follows Scala rules that `None === None` is `true`". Generated SQL: ``_.capital `=` myOptionalCityId`` → `WHERE (country0.capital = ?)` (0 rows for `None`); `_.capital === myOptionalCityId` → `WHERE (country0.capital IS NOT DISTINCT FROM ?)` (7 rows). Cheat sheet: "`a === b` | `a IS NOT DISTINCT FROM b` or `a = b`". (The docs say "always `false`"; in SQL the result is NULL, which `WHERE` treats as not true. That gloss is mine, not the docs'.)

Option operations compile to **nothing** in SQL, relying on NULL propagation: cheat sheet "`a.map(b)`
| `b`", "`a.flatMap(b)` | `b`", "`a.getOrElse(b)` | `COALESCE(a, b)`", "`a.isDefined` | `a IS NOT
NULL`". Reference "Optional.map": `d.myInt.map(_ + 10)` → `(opt_cols0.my_int + ?) AS my_int`. "Optional.mapGet": "You can use `.get` to turn an `Expr[Option[V]]` into an `Expr[V]`. This follows SQL semantics, such that `NULL`s anywhere in that selected column automatically will turn the whole column `None` (if it's an `Expr[Option[V]]` column) or `null` (if it's not an optional column)". So `.get` is an unchecked cast: an `Expr[Int]` can be NULL at run time. "`.filter` follows normal Scala semantics, and translates to a `CASE`/`WHEN (foo)`/`ELSE NULL`". Any `Expr[T]` widens implicitly to `Expr[Option[T]]` (`implicit def optionalize`), which is why `_.courierId === _.id` compiles. Sorting: `.nullsFirst`/`.nullsLast`. Boolean logic on `Expr[Boolean]` is passed straight to SQL (`a && b` → `a AND b`), so three-valued logic is the database's; there is no typed "unknown".

## e. What stays unchecked; comparison with the real schema

**Nothing compares the case classes with the database.** No compile-time connection, no check call, no codegen. I found no statement in the docs that says so in those words; the evidence is by absence (a search of the repo's Scala and markdown for `information_schema`, `validate`, `checkSchema` finds nothing) plus design.md Non-Goal 6: "**Schema management and migrations**: ScalaSql focuses primarily on writing queries to create, read, update, and delete rows from existing tables.. DDL statements like `CREATE TABLE`, `CREATE TYPE`, `ALTER TABLE`, etc. are out of scope and will need to be managed separately (e.g. by a tool like [FlyWay](https://flywaydb.org/))". The library's own tests keep hand-written per-database DDL files (`postgres-customer-schema.sql`, `sqlite-customer-schema.sql`, ...) beside the case classes. A request to create tables from case classes (issue #100, 29 Sep 2025) was closed without that feature.

Stated type-safety aim (design.md "Type Safety"): "ScalaSql queries that compile successfully should be valid SQL queries running on the database, and not fail at runtime due to some unsupported operation in the underlying database"; "ScalaSql queries that fail to compile should indicate an issue in the underlying SQL, and not fail to compile due to some limitation in the ScalaSql library"; and the admission: "ScalaSql's type safety is not 100%. Databases often have very different type systems- both different from each other and different from Scala - which makes 100% precise type-safety impossible."

Left to run time, with evidence:
- wrong table/column names or types versus the real schema (driver error on first run);
- `.single` cardinality: `assert(results.size == 1, s"Single row query must return 1 result, not ${results.size}")` (`[repo]/scalasql/core/src/DbApi.scala`), a `java.lang.AssertionError` in tests;
- constraint violations (JDBC exception, task 5);
- `Option.get`, and `toExpr`: "if the `Select` returns more than one row or column, the database may select a row arbitrarily or will throw an exception at runtime";
- mixing dialects across files compiles (discussion #26, lihaoyi, 29 Aug 2024: "You do need to `import SqliteDialect.*` in every file. We can't guard against everything at compile time");
- numeric typing: issue #103 "ExprNumericOps is not typesafe with PostgreSQL" (16 Dec 2025, open): `pop * pct` (Int × Double) types as `Expr[Int]` and fails with "PSQLException: Bad value for type int : 16750695023.881126";
- invalid SQL that type-checks: #113 "take(m).drop(n) with n > m generates negative LIMIT", #117 "WithCte.filter swaps lhs/rhs", #102 subquery `toExpr` without parentheses, #4 flatMap;
- `runSql[R]`/`runRaw[R]` result types are asserted by the caller;
- a column used outside its table renders `SCALASQL_MISSING_TABLE_<name>.<col>` into the SQL (`Column.renderToSql0`) rather than failing in Scala.

## f. The generated SQL and who controls it

Generated at **run time**, each time `db.run` is called, by walking the query objects into a `SqlStr` ("A SQL query with interpolated `?`s expressions and the associated interpolated values ... Accumulates SQL snippets, parameters, and referenced expressions in a tree structure to minimize copying overhead, until [[SqlStr.flatten]] is called"). Design goal 7: "Simple translation to SQL: ScalaSql translates Scala expressions to SQL queries in a straightforward manner, without complex query optimizations or transformations. This makes it easy to predict what query your ScalaSql code will generate, or match up queries in your database logs with callsites on your Scala code." Comparison table rows: "Compile-Time Query Generation | No" (Quill Yes; all others No) and "Query Optimizer | No" (Quill Yes, SLICK Yes).

Why not compile time — Non-Goal 2, in full: "**Compile-time query generation**: like [ZIO-Quill](https://github.com/zio/zio-quill). Not because I don't want it: high runtime performance + compile-time logging of queries is great!. But because compile-time query generation adds enough complexity that I wouldn't able to implement it in a reasonable timeframe and won't be able to maintain it effectively on a shoe-string time budget going forward." Goal 5: "**Low implementation/maintenance burden**: we don't have a VC funded company behind this library, so it should be both implementable and maintainable by <1 person in free time".

Shape of the SQL (documented output): tables aliased `city0`, `country1`; every selected column labelled (`city0.countrycode AS countrycode`, tuples `AS res_0`, nested `res_0_id`); all values as `?` parameters; predicates parenthesised; stacked `.filter`s joined with `AND`; no `SELECT *`. Subqueries appear only where needed (after `take`, `groupBy` then `join`, or forced), and only the columns used are selected:
```sql
SELECT countrylanguage1.language AS res_0, subquery0.name AS res_1
FROM (SELECT country0.code AS code, country0.name AS name, country0.population AS population
  FROM country country0 ORDER BY population DESC LIMIT ?) subquery0
JOIN countrylanguage countrylanguage1 ON (subquery0.code = countrylanguage1.countrycode)
ORDER BY res_0
```
(tutorial "Subqueries"). `.subquery` is documented as "useful in cases where the database query plan changes based on whether a subquery is present or not". The author's framing of the trade (design.md, "SLICK"): "the increased _predictability_ and _simplicity_ of not doing advanced query optimizations in the application layer more than make up from the increased performance from the optimized database queries. For the rare scenarios where this is not true, the developer can fall back to raw SQL".

Seeing it: `db.renderSql(query)` / `dbClient.renderSql(query)` without running; `Config.logSql(sql, file, line)` gets each executed statement with the call site (`sourcecode.FileName`, `Line` are implicit parameters of `run`). Dialects differ where needed: "ScalaSql may generate different SQL in certain cases for different databases, due to differences in how each database parses SQL."

Dialects (`[repo]/scalasql/src/dialects/`): `trait Dialect extends DialectTypeMappers` holds the `TypeMapper`s and the implicit conversions that give `Expr[T]` its methods; `PostgresDialect`, `MySqlDialect`, `SqliteDialect`, `H2Dialect`, `MsSqlDialect` override or add (MySQL `CONCAT` instead of `||`, its own `OnConflictUpdate` rendering `ON DUPLICATE KEY UPDATE`; `ReturningDialect` and `OnConflictOps` only where supported). Design: "Queries that only work on one database or another should only compile successfully when using that database's dialect."

Coverage claim (design.md "Comparisons"): "As a result of its simplicity, ScalaSql is able to cover much more SQL functionality than most other query libraries in the Scala ecosystem: window functions, common table expressions, returning/on-conflict handling, transaction rollbacks and savepoints. These are things that libraries like Quill, SLICK, etc. typically do not model and expose to users."

## g. Dropping to hand-written SQL

Three levels (cheat sheet "Call Styles"; reference "DbApi"):
- `sql"..."` interpolator: `db.runSql[Seq[Foo[Id]]](sql"SELECT * FROM foo WHERE foo.my_str = $str")`, `db.updateSql(sql"UPDATE foo SET my_int = 123 WHERE foo.my_str = $str"): Int`. "The `sql"..."` string interpolator automatically converts interpolated values into prepared statement variables, avoidin SQL injection vulnerabilities. You can also interpolate other `sql"..."` strings, or finally use `SqlStr.raw` for the rare cases where you want to interpolate a trusted `java.lang.String`". "`db.runSql` supports the all the same data types as `db.run`: primitives, date and time types, tuples, `Foo[Sc]` `case class`s, and any combination of these." e.g. `db.runSql[(String, LocalDate, Buyer[Sc])](sql"SELECT name, date_of_birth, * FROM buyer WHERE id = $filterId")`.
- raw strings: `db.runRaw[String]("SELECT name FROM buyer WHERE id = ?", Seq(2))`, `db.updateRaw(sql, Seq(...))` (variables are `Seq[Any]`).
- custom typed functions inside the DSL (tutorial "Custom Expressions"): `def rawToHex(v: Expr[String]): Expr[String] = Expr { implicit ctx => sql"RAWTOHEX($v)" }`, then `.map(c => rawToHex(c.name))` → `SELECT RAWTOHEX(city0.name) AS res ...`. "it is expected that you will need to build up your own library of custom `Expr[T]` functions to to access less commonly used functions". The README's TODO: "Make `implicit ctx =>` for defining `sql"..."` snippets optional".

What is lost with `runSql`/`runRaw`: the result type `R` is asserted, columns are read **by position** through `Queryable.Row[?, R]` (the `ResultSetIterator` just increments an index), and nothing checks the SQL text. A custom `Expr { ... }` keeps composition but its declared type is trusted. Design Non-Goal 4: "**Full Coverage of SQL APIs** ... We thus do not aim to have complete coverage, aiming instead for common use cases and leaving more esoteric things to the user to either extend the library to support or drop down to raw SQL." Goal 6: "**90% coverage of common SQL APIs, user-extensible to handle the rest**".

## h. Testing without a database

For users: only the SQL text can be checked without a database (`dbClient.renderSql(q)` needs a `DbClient`, hence a `java.sql.Connection` or `DataSource` object, but sends nothing). There is no mock or in-memory interpreter of queries; the docs and tutorial use in-memory H2/SQLite. `trait DbApi` "is intentionally a pure interface so you can feel free to write your own implementations or wrappers" (lihaoyi, issue #51, 27 Dec 2024).

The library's own suite runs against real databases: `developer.md`: "Before running the unit tests ... **Start Docker on Your Machine**". Each test trait (e.g. `OnConflictTests`) is instantiated once per database in `[repo]/scalasql/test/src/ConcreteTestSuites.scala` (`package postgres { object SelectTests extends SelectTests with PostgresSuite ... }`, likewise MySQL, SQLite, H2, MS SQL, HikariCP). Each case goes through `TestChecker.apply(query = Text { ... }, sql = "...", sqls = Seq(...), value = ..., docs = "...")` (`[repo]/scalasql/test/src/utils/TestChecker.scala`), which (1) renders the query and asserts the SQL equals one of the expected strings after whitespace normalisation (`sqls` lists per-dialect alternatives), (2) runs it in a transaction against the database and asserts the value, and (3) records the source text of the query (`sourcecode.Text`), the matched SQL and the result. `docs/generateDocs.mill` turns those records into `docs/reference.md` (13,337 lines, headed "GENERATED SOURCES, DO NOT EDIT DIRECTLY"; "This page contains example queries for the ScalaSql, taken from the ScalaSql test suite"), and the tutorial is extracted from `WorldSqlTests.scala` by `// +DOCS` / `// -DOCS` comment markers. developer.md: "Note that ScalaSql's reference docs are extracted from the test suite, and thus we need to make sure to run the test suite before re-generating them." The same checker doubles as a benchmark of SQL generation: `SCALASQL_RUN_BENCHMARK=5000 ./mill -i -w __.test scalasql.sqlite.SubQueryTests.deeplyNested` loops `dbClient.renderSql(query.value)`.

Compile-failure tests: essentially none. `FailureTests.scala` ("Things that should not compile or should give runtime errors") holds two run-time checks (`Expr#toString`, expression identity).

## i. Transactions and effects in types

No effect type in core. `db.run(q): R` blocks and returns the value; failures are exceptions. `dbClient.transaction { db => ... }` passes a `DbApi.Txn` (extends `DbApi` with `savepoint`, `rollback()`, `addTransactionListener`); the block's value is returned. The tutorial writes `implicit db =>`, but no core method takes an implicit `DbApi` (grep of the non-test sources finds none); the handle is passed explicitly, and users thread it through their own functions (discussion
#26: `def getOrElse(txn: DbApi.Txn, name: String, default: Int): Int`). Whether a function needs a
transaction is visible only as a `DbApi.Txn` (vs `DbApi`) parameter. Isolation level: `db.updateRaw("SET TRANSACTION ISOLATION LEVEL SERIALIZABLE")`. Streaming: `db.stream(q): geny.Generator[R]`. `getAutoCommitClientConnection` exists but "should be avoided in most production environments in favor of `.transaction{...}` blocks".

Non-Goal 1: "**Novel Programming Paradigms**: [SLICK] went all-in on Reactive/Async programming, while large portions of the Scala community are all in on various flavors of pure functional programming (IO Monads, Finally Tagless, etc.). ScalaSql doesn't know about any of that: it performs the bare minimum translation of Scala code to blocking JDBC executions and JDBC result sets back to Scala values. Anyone who wants something different can wrap as necessary." Design, "SLICK": "We assume that most applications are not ultra-high-concurrency, and blocking database operations are fine. If slow languages with blocking operations are enough for ultra-large-scale systems like Dropbox (Python), Instagram (Python), Youtube (Python), Github (Ruby), and Stripe (Ruby), they should be enough for the vast majority of systems a developer may want to build." Post, on Slick: "the DBIO[T] monad adds a ton of complexity ... SLICK's DBIO[T] monad has map, filter, flatMap operations that look very similar to the map, filter and flatMap operations that SLICK's Query[T] type have."

Pressure from effect-system users changed the API later: issue #99 "`transaction` API is problematic, can we just have a `getConnection` style API?" (23 Sep 2025: "the lifecycle of the transaction object is tied to the control flow of the application") led to 0.3.0's `UseBlock`: `dbClient.transaction` is now a `UseBlock[DbApi.Txn]` with `allocate(): (A, Option[Throwable] => Unit)` beside `apply` ("especially useful when delaying side-effects with FP libraries like cats-effect or ZIO. **Important:** `allocate()` is impure"). 0.3.2 adds `scalasql-zio`: `type DbOp[+A] = ZIO[ZDbTxnApi, DbException, A]`, `ZDbClient.transaction: for _ <- DbOp.run(...) ...` ("Queries run as ZIO effects, with JDBC errors wrapped in `DbException`"). There the need for a transaction does show in the type (the `ZDbTxnApi` environment).

## j. Error messages and compile times

Compile times: NOT VERIFIED. I found no benchmark, doc statement or issue about compile time. The one related change is PR #86 "Reduce inlined bytecode size" (31 May 2025), after SimpleTable.

Error messages, evidence from issues:
- #91 (liufengyun, 10 Jul 2025, open) "Misleading error message when `=` is used instead of `:=`": `_.rating = 3` gives "value rating is not a member of scalasql.namedtuples.SimpleTable.Record[City, scalasql.query.Column]". "However, the field is there."
- #92 (18 Aug 2025, open) "Strange compile error: "No given instance of type Queryable[…]" when used with ZIO": "No given instance of type scalasql.core.Queryable[scalasql.query.InsertColumns[[T[_$2]] =>> scalasql.namedtuples.SimpleTable.MapOver[Playground.Test, T], Playground.Test], R] was found for parameter qr of method run in trait DbApi. ... Note: a match type could not be fully reduced: trying to reduce scalasql.namedtuples.SimpleTable.MapOver[Playground.Test, T] failed since selector T[...Tombstone.type] does not match ... and cannot be shown to be disjoint from it either." lihaoyi: "It seems the target-typing caused by the return type of the block is what is causing problems".
- #98 (22 Sep 2025, open) "SimpleTable does not work with opaque types": "value === is not a member of com.example.UserId match { case scalasql.namedtuples.SimpleTable.Nested => ... }"; bishabosha: "the match type reducer will give up as soon as you try to compare an abstract type", and one fix he lists is "Redesign using a macro to generate a "shape" type representing the structure of the classes". Also #104 "Expr Ops not handling variance (opaque types)".
- #21 (9 Aug 2024, open) "Compilation fails with Scala 3 -Xcheck-macros": "ScopeException: Expression created in a splice was used outside of that splice" in `TableMacro.scala`.
- Run-time cost of generation showed up as bugs: #5 "Huge memory increase in `renderSql` with scala 2.13.13 (OOM)" and #59 "OutOfMemoryError in renderSql with Scala 3.4.0" (both closed; #59: "Does work with Scala 3.5.2…"). Early commits (Dec 2023) are tuning: "optimize SqlStr, add benchmark flag", "make SqlStr.Flattened use Arrays for better perf". The post concedes "we lose Quill's zero-runtime-overhead performance". No published numbers: NOT VERIFIED.
- The general failure mode of a missing `Queryable` or `TypeMapper` is a "No given instance" error naming those typeclasses; I did not find doc text discussing it. NOT VERIFIED beyond #92.

Other open weaknesses (issue list, 24 Dec 2026): #118 "startsWith / endsWith / contains do not escape LIKE wildcards in user input"; #119 identifier escaping; #116 `camelToSnake` on `XMLParser`;
#115 `OptionType.put always passes JDBCType.NULL`; #40 "Support for Array fields like uuid[] on
Postgres" (Oct 2024); #93 "`.maxByOption` should return the entire row"; #67 Postgres row-level security; discussions #96 JSON types, #64 PGVector. README "TODO": "JSON columns", "Add datetime functions".

## k. What the author and users would do differently; comparisons

Author's reasons against the alternatives (design.md "Comparisons", exact):

|                                    | ScalaSql | Quill     | SLICK      | Squeryl | ScalikeJDBC | Doobie |
|------------------------------------|----------|-----------|------------|---------|-------------|--------|
| Async/Monadic                      | No       | Yes (ZIO) | Yes (DBIO) | No      | No          | Yes    |
| Compile-Time Query Generation      | No       | Yes       | No         | No      | No          | No     |
| Scala-collection-like Query DSL    | Yes      | Yes       | Yes        | No      | No          | No     |
| Query Optimizer                    | No       | Yes       | Yes        | No      | No          | No     |
| ORM/ActiveRecord-esque Features    | No       | No        | No         | Yes     | Yes         | No     |
| Lightweight Model Class Definition | Yes      | Yes       | No         | No      | No          | Yes    |

"ScalaSql aims to be a stripped-down version of the more sophisticated database libraries in the Scala ecosystem, focused purely on converting scala "query" data structures to SQL and SQL ResultSets back to Scala data types."

- **Quill**: "Quill focuses a lot on compile-time query generation, while ScalaSql does not. Compile-time query generation has a ton of advantages - zero runtime overhead, compile time query logging, etc. - but also comes with a lot of complexity, both in user-facing complexity and internal maintainability: 1. From a user perspective, Quill naturally does not support the entire Scala language as part of its queries, and my experience using it is that the boundary between what's "supported" vs "not" is often not clear. For example, a `String` in Quill exposes all `java.lang.String` operations to dot-completion, even though only a few are valid translated to SQL, and even for those it is unclear what they are translated into: jump-to-definition just takes you to `java.lang.String` sources. With ScalaSql, dot-completion exposes a minimal subset of operations valid for translation to SQL, and for any of them you can jump-to-definition to easily see the exact SQL string that it generates. 2. From a maintainers perspective, Quill's compile-time approach means it needs two completely distinct implementations for Scala 2 and Scala 3, and is largely implemented via relatively advanced compile-time metaprogramming techniques." "Problem (1) in particular seems fundamental ... Scala.js supports the full Scala language and a huge fraction of the Scala ecosystem compiled to Javascript, while Quill supports a tiny subset the Scala language and none of the Scala ecosystem compiled to SQL." "ScalaSql thus aims to bring the difference between Scala and SQL front-and-center, rather than trying to blur the lines like Quill does. ScalaSql makes you work with `Expr[T]` types in your queries different from raw `T`s, and it provides each `Expr[T]` type with its own set of extension methods different from those available on the underlying `T` type." Post: "You can perform .<tab> completion on a String in Quill and see a hundred different operations, but only 7 of them are actually valid"; "when Quill doesn't work, it fails hard: it generates SQL you didn't expect ... Or it crashes with some obscure macro compile-time query-optimization error that you have no hope of understanding"; "Quill was my original choice to fill the gap in the com-lihaoyi ecosystem ... In my professional work, I've deployed distributed systems with multi-terabyte SQL databases running thousands of queries per second, with all the database traffic going through Quill."
- **SLICK**: "SlICK invests in two major areas that ScalaSql does not: the DBIO Monad for managing transactions, and query optimization. These areas result in a lot of user-facing and internal complexity for the library." Post: "It has a similar design as ScalaSql: constructing query data structures at runtime using familiar collection-like operations that are then translated down to SQL".
- **Squeryl**: "ScalaSql uses a different DSL design from Squeryl, focusing on a Scala-collection-like API rather than a SQL-like API ... Squeryl's DSL on the other hand is unlike Scala collections, but as an embedded DSL is unlike raw SQL as well, making it unfamiliar to people with either Scala or raw SQL expertise."
- **ScalikeJDBC**: "ScalikeJDBC ends up defining a kind of "inner platform" language, within the host Scala language: ScalikeJDBC variables are defined separately using `.syntax` calls, bound using `Foo as f` calls, and then manipulated as part of the query using things like `.where.eq`."
- **Doobie** (whole section): "Doobie aims to let you write raw SQL strings, with some niceties around parameter interpolation and parsing SQL result sets into Scala data structures, but without any kind of strongly-typed data model for the queries you write. ScalaSql also lets you write raw `sql"..."` strings, but the primary interface is meant to be the strongly-typed collection-like API."
- **SLINQ**: not mentioned in design.md, the README or the post at 0.3.2. NOT VERIFIED that any ScalaSql document compares itself with it.

Admitted rough edges: "While ScalaSql still has some syntax edge cases - e.g. using triple `===` instead of double `==`"; "ScalaSql is by no means a simple library, and it may never have the nice compile-time query generation and zero-runtime-overhead performance benefits that Quill provides"; "It provides a database access library with many sacrifices"; "Despite it's thorough internal test suite, it is not as battle-tested as existing libraries like Quill and SLICK with their 10-15 year histories." The goals list starts "**A database library suitable for use for "getting started"**: prioritizing ease of use and simplicity over performance, flexibility, or purity."

What changed since, i.e. what users pushed back on: (1) the `T[_]` parameter → SimpleTable (a); (2) the block-only transaction API → `UseBlock`/`allocate` and a ZIO module (i); (3) Scala 2 dropped so the code can use `NotGiven` etc. (discussion #109: NPCRUS "I found it quite easy to implement with scala3, but will require some shapeless.not or macros shenanigans in order to implement it with scala2"; aboisvert: "I'd love if future versions of scalasql targeted Scala 3 LTS and took full advantage of the newer language"); (4) 0.3.1 "Strict equality in operations" (#112) after #89 "implicit type casting with postgres". A user who reports "the biggest app using Scalasql" (aboisvert, issue #51) defends transactions-by-default: "the design is oriented towards business apps that have a combination of reads/writes, where it's desirable to have transactions, isolation level, consistency across read statements, etc. by default."

Talk: I found no conference talk about ScalaSql (one web search; the author's talks page, https://www.lihaoyi.com/post/TalksIveGiven.html, contains no occurrence of "scalasql"). NOT VERIFIED that none exists.

## Compiled run (mine, 24 Dec 2026)

File: `scalasql-tasks.scala.txt`; output `scalasql-tasks-output.txt` beside it (the first, failed attempt is not kept). scala-cli, Scala 3.7.1, `com.lihaoyi::scalasql:0.3.2`, `org.xerial:sqlite-jdbc:3.43.0.0`, in-memory SQLite, one `DbClient.Connection`. All six tasks compiled with the result types annotated as shown above, and printed (`db.renderSql`, then the result):

```
1: SELECT parcel0.id AS id, parcel0.tracking_code AS tracking_code, parcel0.courier_id AS courier_id, parcel0.weight_grams AS weight_grams, parcel0.created_at AS created_at FROM parcel parcel0 WHERE (parcel0.id = ?)
   Parcel(1,A1,Some(1),700,2026-01-02T03:04:05)
2: SELECT parcel0.id AS id, ... FROM parcel parcel0 WHERE (parcel0.weight_grams > ?) ORDER BY created_at DESC LIMIT ?
3a: SELECT parcel0.id AS res_0_id, ..., courier1.id AS res_1_id, courier1.name AS res_1_name FROM parcel parcel0 JOIN courier courier1 ON (parcel0.courier_id = courier1.id)
3b: SELECT (same columns) FROM parcel parcel0 LEFT JOIN courier courier1 ON (parcel0.courier_id = courier1.id)
   Vector((Parcel(1,A1,Some(1),...),Some(Courier(1,Swift))), (Parcel(2,B2,None,300,...),None), (Parcel(3,C3,Some(1),...),Some(Courier(1,Swift))))
3c: SELECT parcel0.tracking_code AS res_0, courier1.name AS res_1 FROM parcel parcel0 LEFT JOIN courier courier1 ON (parcel0.courier_id = courier1.id)
   Vector((A1,Some(Swift)), (B2,None), (C3,Some(Swift)))
4: SELECT event0.parcel_id AS res_0, COUNT(1) AS res_1 FROM event event0 GROUP BY event0.parcel_id
   Vector((1,2), (2,1))
7 (reusable query inside a query): SELECT COUNT(1) AS res FROM event event0 WHERE (event0.parcel_id IN (SELECT parcel1.id AS res FROM parcel parcel1 WHERE (parcel1.weight_grams > ?)))
5: INSERT INTO parcel (tracking_code, courier_id, weight_grams, created_at) VALUES (?, ?, ?, ?) ON CONFLICT (tracking_code) DO NOTHING
   0
5b (no ON CONFLICT): org.sqlite.SQLiteException: [SQLITE_CONSTRAINT_UNIQUE] A UNIQUE constraint failed (UNIQUE constraint failed: parcel.tracking_code)
6a: UPDATE parcel SET weight_grams = ? WHERE (parcel.id = ?)      -> 1
6b: INSERT INTO event (parcel_id, kind, at) VALUES (?, ?, ?)       -> 1
```

Observations from the run, not from the docs:
- `_.courierId === _.id` (an `Expr[Option[Int]]` against an `Expr[Int]`) compiled and rendered a plain `=` on SQLite, not `IS NOT DISTINCT FROM`. I did not trace which overload chose that. NOT VERIFIED why.
- In 5b the insert left out the nullable `courierId`: omitting columns is unchecked, so a missing NOT NULL column would also be a run-time error.
- First attempt's compile errors, as evidence for (j). Writing the query's type by hand hit two name traps: `Select` after `import SqliteDialect.*` is a different trait ("Found: scalasql.query.Select[Parcel[scalasql.core.Expr], Parcel[scalasql.Sc]] Required: scalasql.SqliteDialect.Select²[...] where: Select is a trait in package scalasql.query, Select² is a trait in object SqliteDialect"), and `JoinNullable` is not exported by `import scalasql.*` ("Not found: type JoinNullable"), although the tutorial calls it `scalasql.JoinNullable[T]`; it is `scalasql.core.JoinNullable`. That one missing name then cascaded into three unrelated-looking errors on the following `.map` and `db.run`: "Found: (c : Nothing) Required: ?{ map: ? }", "No best given instance of type scalasql.core.Queryable.Row[(T1, T2), R2] was found for parameter qr of method map in trait Select ... both method LocalDateType in trait SqliteDialect and method UtilDateType in trait SqliteDialect match type scalasql.core.TypeMapper[R2]", and "No given instance of type scalasql.core.Queryable[Q, R] was found for parameter qr of method run in trait DbApi ... scalasql.SqliteDialect.EnumType[R](/* missing */summon[String => R])".
- Compile time was not measured.
