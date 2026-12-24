# Slick: evidence notes

Gathered 24 Dec 2026. Sources read in this session:

- The Slick repository at tag `v3.6.1` (docs source `doc/paradox/*.md`, the compiled doc examples `doc/code/*.scala`,
  library source, testkit tests), and at `main` commit `58b5c025` (18 Dec 2026) for what Slick 4 changes.
  URL pattern: `https://github.com/slick/slick/blob/v3.6.1/<path>` and `https://github.com/slick/slick/blob/main/<path>`.
  The rendered manual is the same text at `https://scala-slick.org/doc/3.6.1/<page>.html` (rendered pages NOT fetched;
  I read the markdown they are built from).
- GitHub issues and PRs via the GitHub API (numbers given), three web pages (URLs given).

"[3.6.1]" = read at tag v3.6.1. "[main]" = read at main, 18 Dec 2026.

## Version, dates, Scala 3

- **Current stable: 3.6.1, published 16 May 2025** (`gh api repos/slick/slick/releases`: `v3.6.1 2025-05-16`).
  Before it: 3.6.0 (12 Mar 2025), 3.5.2 (1 Oct 2024), 3.5.1 (14 Apr 2024), 3.5.0 (7 Mar 2024).
- **Pre-releases: 4.0.0-RC1 (19 Jun 2026), 4.0.0-RC2 (7 Sep 2026).** No 4.0.0 final found as of 24 Dec 2026.
  Repo last pushed 21 Dec 2026, so it is active. https://github.com/slick/slick/releases
- **Scala 3: yes, since 3.5.0.** "Slick 3.5.0 supports Scala 3 as well as Scala 2."
  (`doc/paradox/upgrade.md` [3.6.1]). 3.6.1 builds for 2.12.20, 2.13.16 and 3.3.1 (`project/Dependencies.scala`
  [3.6.1]); main builds 2.12.21, 2.13.18, 3.9.0. Slick 4: "Slick 4 supports **Scala 2.12**, **Scala 2.13**, and
  **Scala 3** (primary)." (`doc/paradox/migrating-to-slick4.md` [main]).
- **Scala 3 cost: the `tsql` compile-time-checked SQL interpolator was removed** to get there (see e, g below).
- Maintenance: community-maintained. nafg (maintainer) on issue #497, 6 Nov 2022: "Slick is community-maintained.
  That means that it depends on the people who want changes to contribute those changes."
  https://github.com/slick/slick/issues/497
- Slick 4 (PR #3542 "Slick 4", merged 8 Jun 2026, by hvesalai) changes the execution layer only: "The query DSL, SQL
  compiler pipeline, `DBIOAction` type and phantom effect system (`Effect.Read`/`Write`/`Schema`/`Transactional`), all
  database profiles, and all SQL generation code are **completely unchanged**." (`migrating-to-slick4.md` [main]).
  So the query-typing story below holds for both 3.6.1 and 4.0.0-RC2.

## The six tasks

All snippets below are MY ADAPTATIONS to the courier/parcel/event schema, NOT CHECKED BY A COMPILER. Each names the
doc example it follows. Slick 3.6.1 style, `import slick.jdbc.PostgresProfile.api.*`.

### Schema declaration (adapted)

Adapted from the docs' mapped-table example, `doc/code/LiftedEmbedding.scala` [3.6.1] `#maptotable`:

```scala
case class Person(id: Option[Int], first: String, last: String)

class People(tag: Tag) extends Table[Person](tag, "person") {
  def id = column[Int]("id", O.PrimaryKey, O.AutoInc)
  def first = column[String]("first")
  def last = column[String]("last")
  def * = (id.?, first, last).mapTo[Person]
}
val people = TableQuery[People]
```

and the foreign-key example (`#foreignkey`):
`def supplier = foreignKey("SUP_FK", supID, suppliers)(_.id, onUpdate = ForeignKeyAction.Restrict, onDelete = ForeignKeyAction.Cascade)`.

Adaptation:

```scala
import java.time.Instant
case class Courier(id: Long, name: String)
case class Parcel(id: Long, trackingCode: String, courierId: Option[Long], weightGrams: Int, createdAt: Instant)
case class Event(id: Long, parcelId: Long, kind: String, at: Instant)

class Couriers(tag: Tag) extends Table[Courier](tag, "courier") {
  def id   = column[Long]("id", O.PrimaryKey, O.AutoInc)
  def name = column[String]("name")
  def *    = (id, name).mapTo[Courier]
}
val couriers = TableQuery[Couriers]

class Parcels(tag: Tag) extends Table[Parcel](tag, "parcel") {
  def id           = column[Long]("id", O.PrimaryKey, O.AutoInc)
  def trackingCode = column[String]("tracking_code", O.Unique)
  def courierId    = column[Option[Long]]("courier_id")          // nullable column = Option
  def weightGrams  = column[Int]("weight_grams")
  def createdAt    = column[Instant]("created_at")
  def *            = (id, trackingCode, courierId, weightGrams, createdAt).mapTo[Parcel]
  def courier      = foreignKey("parcel_courier_fk", courierId, couriers)(_.id.?)   // UNSURE: FK from Option column; shape of `_.id.?` not checked
}
val parcels = TableQuery[Parcels]

class Events(tag: Tag) extends Table[Event](tag, "event") {
  def id       = column[Long]("id", O.PrimaryKey, O.AutoInc)
  def parcelId = column[Long]("parcel_id")
  def kind     = column[String]("kind")
  def at       = column[Instant]("at")
  def *        = (id, parcelId, kind, at).mapTo[Event]
  def parcel   = foreignKey("event_parcel_fk", parcelId, parcels)(_.id)
}
val events = TableQuery[Events]
```

`O.Unique` and `java.time.*` are documented: "`Unique`: Add a uniqueness constraint to the DDL statement for the
column." and "Java 8 date and time types: java.time.*" (`doc/paradox/schemas.md` [3.6.1]).

### 1. A row by id

Doc basis (`doc/paradox/queries.md` [3.6.1]): "If you only want a single result value, you can call `head` or
`headOption` on the `result` Action." Doc example of a filter (`LiftedEmbedding.scala` `#filtering`):
`val q1 = coffees.filter(_.supID === 101)`. From `OrmToSlick.scala` `#slickRelationships`:
`db.run(chrisQuery.withAddress.result.head)`.

```scala
def parcelById(id: Long): DBIO[Option[Parcel]] =
  parcels.filter(_.id === id).result.headOption
val f: Future[Option[Parcel]] = db.run(parcelById(42L))
```

Precompiled form, after the doc's `#compiled1` (`val userNameByIDRangeCompiled = Compiled(userNameByIDRange _)`):

```scala
val parcelByIdC = Compiled((id: Rep[Long]) => parcels.filter(_.id === id))
parcelByIdC(42L).result.headOption
```

### 2. Filtered, ordered, limited list

Doc originals (`#filtering`, and `SqlToSlick.scala` `#slickQueryOrderBy`):
`val q2 = coffees.drop(10).take(5)`, `val q3 = coffees.sortBy(_.name.desc.nullsFirst)`,
`people.sortBy(p => (p.age.asc, p.name)).result`.

```scala
val heavyRecent: DBIO[Seq[Parcel]] =
  parcels.filter(_.weightGrams > 1000).sortBy(_.createdAt.desc).take(20).result
```

### 3. Inner join, left join, and the type of the nullable side

Doc original (`doc/code/JoinsUnions.scala` [3.6.1] `#explicit`), quoted exactly:

```scala
val innerJoin = for {
  (c, s) <- coffees join suppliers on (_.supID === _.id)
} yield (c.name, s.name)
// compiles to SQL (simplified):
//   select x2."COF_NAME", x3."SUP_NAME" from "COFFEES" x2
//     inner join "SUPPLIERS" x3
//     on x2."SUP_ID" = x3."SUP_ID"

val leftOuterJoin = for {
  (c, s) <- coffees joinLeft suppliers on (_.supID === _.id)
} yield (c.name, s.map(_.name))
// compiles to SQL (simplified):
//   select x2."COF_NAME", x3."SUP_NAME" from "COFFEES" x2
//     left outer join "SUPPLIERS" x3
//     on x2."SUP_ID" = x3."SUP_ID"
```

Adaptation:

```scala
// inner: events with their parcel.  Query[(Events, Parcels), (Event, Parcel), Seq]
val evWithParcel = events.join(parcels).on(_.parcelId === _.id)

// left: every parcel, with its courier if any.
// lifted element type (Parcels, Rep[Option[Couriers]]); result rows (Parcel, Option[Courier])
val parcelWithCourier = parcels.joinLeft(couriers).on(_.courierId === _.id)
val names: DBIO[Seq[(String, Option[String])]] =
  parcelWithCourier.map { case (p, c) => (p.trackingCode, c.map(_.name)) }.result
```

**The nullable side's type:** the whole right-hand row is wrapped: `Rep[Option[Couriers]]` in the query, and
`Option[Courier]` in results; a column picked from it with `.map(_.name)` is `Rep[Option[String]]`. Evidence:

- "Note the use of `map` in the `yield` clauses of the outer joins. Since these joins can introduce additional NULL
  values (on the right-hand side for a left outer join, on the left-hand sides for a right outer join, and on both
  sides for a full outer join), the respective sides of the join are wrapped in an `Option` (with `None` representing
  a row that was not matched)." (`doc/paradox/queries.md` [3.6.1])
- "In order to represent this in a clean way even in the presence of mapped types, Slick lifts the whole side of the
  join into an `Option`. This goes a bit further than the SQL semantics because it allows you to distinguish a row
  which was not matched in the join from a row that was matched but already contained nothing but NULL values."
  (`doc/paradox/sql-to-slick.md` [3.6.1])
- Scaladoc of `joinLeft` (`slick/src/main/scala/slick/lifted/Query.scala` [3.6.1]): "The right side of the join is
  lifted to an `Option`. If at least one element on the right matches, all matching elements are returned as `Some`,
  otherwise a single `None` row is returned." Signature:
  `def joinLeft[E2, U2, D[_], O2](q2: Query[E2, ?, D])(implicit ol: OptionLift[E2, O2], sh: Shape[FlatShapeLevel, O2, U2, ?])`.
- Note `_.courierId === _.id` compares `Rep[Option[Long]]` with `Rep[Long]`; this is allowed through the
  `OptionMapper2` implicit on `===` (`ExtensionMethods.scala` [3.6.1]:
  `def === [P2, R](e: Rep[P2])(implicit om: o#arg[B1, P2]#to[Boolean, R])`), giving `Rep[Option[Boolean]]`.
  That this exact pair type-checks in my adaptation: NOT VERIFIED by a compiler.
- The cost: this "discriminator" is the cause of open issue #1413, "Left-join discriminators force unnecessary
  subqueries (3+ joinLeft, or joinLeft under a union)" (see f).

Monadic (for-comprehension) inner join, doc original `#implicitInner`:
`for { c <- coffees; s <- suppliers if c.supID === s.id } yield (c.name, s.name)` with documented SQL
`select x2."COF_NAME", x3."SUP_NAME" from "COFFEES" x2, "SUPPLIERS" x3 where x2."SUP_ID" = x3."SUP_ID"`.

### 4. Group-by with aggregate

Doc original (`SqlToSlick.scala` [3.6.1] `#slickQueryGroupBy`):

```scala
people.groupBy(p => p.addressId)
       .map{ case (addressId, group) => (addressId, group.map(_.age).avg) }
       .result
```

and `LiftedEmbedding.scala` `#aggregation3`: `(supID, css.length, css.map(_._1.price).avg)` with documented SQL
`select x2."SUP_ID", count(1), avg(x2."PRICE") from "COFFEES" x2, "SUPPLIERS" x3 where x3."SUP_ID" = x2."SUP_ID" group by x2."SUP_ID"`.

```scala
val eventsPerParcel: DBIO[Seq[(Long, Int)]] =
  events.groupBy(_.parcelId).map { case (parcelId, group) => (parcelId, group.length) }.result
```

Rule: a `groupBy` must be followed at once by a `map` that aggregates: "The intermediate query `q` contains nested
values of type `Query`. These would turn into nested collections when executing the query, which is not supported at
the moment. Therefore it is necessary to flatten the nested queries immediately by aggregating their values"
(`queries.md` [3.6.1]). Breaking the rule compiles and fails at run time: open issue #490 "better error message for
groupBy without subsequent map" (opened 2013, still open) shows
`scala.slick.SlickException: No type for symbol s2 found in Coll[NominalType(...)...]`.
https://github.com/slick/slick/issues/490

### 5. Insert that may clash with the unique key

There is no typed "conflict" result. The clash is a **failed action carrying the JDBC driver's `SQLException`**, seen
either as a failed `Future` or, with `.asTry`, as a `Failure` value. Slick's own test
(`slick-testkit/src/main/scala/com/typesafe/slick/testkit/tests/InsertTest.scala` [3.6.1], `testUniqueInsert`),
quoted exactly:

```scala
( atq += ARow("unique@site.com") ).asTry.map{
  case Failure(e:java.sql.SQLException) if e.getMessage.toLowerCase.contains("unique") => ()
  case Failure(e:java.sql.BatchUpdateException) if e.getMessage.toLowerCase.contains("unique") => ()
  case Failure( e ) => throw e
  case Success(_) => throw new Exception("Should have failed with UNIQUE constraint violation")
},
```

(The test recognises the violation by searching the message text for "unique".) Adaptation:

```scala
val p = Parcel(0L, "TRK-1", None, 500, Instant.now())
val tryInsert: DBIO[Either[java.sql.SQLException, Long]] =
  ((parcels returning parcels.map(_.id)) += p).asTry.map {
    case Success(id)                        => Right(id)
    case Failure(e: java.sql.SQLException)  => Left(e)   // inspect e.getSQLState yourself (23505 on PostgreSQL: NOT VERIFIED here)
    case Failure(e)                         => throw e
  }
```

`returning` is from doc `#insert3`: `(users returning users.map(_.id)) += User(None, "Stefan", "Zeiger")`.

**ON CONFLICT support: none in the typed API.** The only upsert is `insertOrUpdate`, keyed on the **primary key**,
not on an arbitrary unique column:

- "Upserting is performed by supplying a row to be either inserted or updated. The object must contain the table's
  primary key, since the update portion needs to be able to find a uniquely matching row." (`queries.md` [3.6.1])
- Doc example `#insertOrUpdate`: `val updated = users.insertOrUpdate(User(Some(1), "Admin", "Zeiger"))` /
  "// returns: number of rows updated".
- On PostgreSQL it is not `ON CONFLICT`; it is two statements. `PostgresProfile.scala` [3.6.1] scaladoc:
  "InsertOrUpdate operations are emulated on the server side with a single JDBC statement executing multiple
  server-side statements in a transaction. This is faster than a client-side emulation but may still fail due to
  concurrent updates." The builder emits `update <t> set ...=? where <pk>=?; insert into <t> (...) select ? ... where
  not exists (select 1 from <t> where <pk>=?)` (`PostgresUpsertBuilder`, same file). Grep of `slick/jdbc/*.scala`
  [3.6.1] for "on conflict": no match. H2 uses `merge into`, MySQL `on duplicate key update`.
- [main] adds a warning that MySQL's form "applies to *any* unique key, not only the primary key. If the new row
  clashes with a different row on a unique non-key column, that other row is updated, including its primary key
  columns (except AutoInc ones), instead of the call failing." (`queries.md` [main])
- So "insert, or do nothing on tracking_code clash" means plain SQL (`sqlu"insert ... on conflict (tracking_code) do
  nothing"`) or catching the exception.

### 6. Partial update plus insert in one transaction

Doc originals: `#update1` `val q = for {c <- coffees if c.name === "Espresso"} yield c.price` /
`val updateAction = q.update(10.49)` with SQL `update "COFFEES" set "PRICE" = ? where "COFFEES"."COF_NAME" = 'Espresso'`;
and `doc/code/Connection.scala` `#transaction`:

```scala
val a = (for {
  ns <- coffees.filter(_.name.startsWith("ESPRESSO")).map(_.name).result
  _ <- DBIO.seq(ns.map(n => coffees.filter(_.name === n).delete): _*)
} yield ()).transactionally

val f: Future[Unit] = db.run(a)
```

Adaptation (needs an implicit `ExecutionContext` in 3.x for the for-comprehension):

```scala
def reweigh(parcelId: Long, grams: Int): DBIO[Unit] =
  (for {
    n <- parcels.filter(_.id === parcelId).map(_.weightGrams).update(grams)   // one column
    _ <- if (n == 1) events.map(e => (e.parcelId, e.kind, e.at)) += ((parcelId, "reweighed", Instant.now()))
         else DBIO.failed(new NoSuchElementException(s"parcel $parcelId"))    // forces rollback
  } yield ()).transactionally
```

Inserting a projection without the AutoInc id follows doc `#insert1`:
`coffees.map(c => (c.name, c.supID, c.price)) += ("Colombian_Decaf", 101, 8.99)`. Rollback by failing is documented:
"In case you want to force a rollback, you can return `DBIO.failed` within a `DBIOAction`." (`doc/paradox/dbio.md`
[3.6.1]).

Limit: an update can only set literal values. "There is currently no way to use scalar expressions or
transformations of the existing data in the database for updates." (`queries.md` [3.6.1]). `set weight = weight + 1`
is issue #497, open since 2013, 107 comments; nafg, 26 Feb 2023: "Ten whole years of no one in the community
contributing a solution :(". https://github.com/slick/slick/issues/497

## Questions a to k

### a. How a table is declared; what is written twice

- By hand: a `Table` subclass with one `def` per column, a `*` projection, and a `TableQuery` value; plus (optionally)
  a case class. "In order to use the Scala API for type-safe queries, you need to define `Table` row classes for your
  database schema." "Every table requires a `*` method containing a default projection." "Alongside the `Table` row
  class you also need a `TableQuery` value which represents the actual database table" (`schemas.md` [3.6.1]).
- Written twice (three times with a case class): each column's name and type appears in the `column[...]` def, in
  the `*` tuple, and in the case class; the row type is also `Table`'s type parameter. The doc comment in
  `LiftedEmbedding.scala`: "// Every table needs a * projection with the same type as the table's type parameter".
  The match between the case class and `*` is checked by the compiler (via `mapTo`/`<>` and `Shape`); the match
  between any of it and the real database is not (see e).
- `mapTo` is a macro: "which uses a compile-time macro to automatically fill in mapping functions"; `TableQuery[T]`
  "is a macro which expands to a proper TableQuery instance that calls the table's constructor" (`schemas.md`).
- Or by codegen from a live database: "By default, the code generator generates `Table` classes, corresponding
  `TableQuery` values ... as well as case classes for holding complete rows of values." (`code-generation.md`
  [3.6.1]). "If you already have a schema in the database, you can also use the code generator to take this work off
  your hands." (`schemas.md`).
- Or the other way: DDL from the Scala declaration: `val schema = coffees.schema ++ suppliers.schema`,
  `schema.create` (`#ddl`).
- Constraints are found by reflection at run time: "All constraints are discovered reflectively by searching for
  methods with the appropriate return types which are defined in the table." (`schemas.md`)

### b. How a column becomes a typed value

Lifted type `Rep[T]`, built with ordinary methods and implicits (no macro or quotation for queries).

- "The API for building queries is a *lifted embedding*, which means that you are not working with standard Scala
  types but with types that are *lifted* into a `Rep` type constructor." "All plain types are lifted into `Rep`. The
  same is true for the table row type `Coffees` which is a subtype of `Rep[(String, Double)]`. Even the literal `8.0`
  is automatically lifted to a `Rep[Double]` by an implicit conversion ... This lifting is necessary because the
  lifted types allow us to generate a syntax tree that captures the query computations." (`queries.md` [3.6.1])
- "Scalar (non-record, non-collection) values are represented by type `Rep[T]` for which an implicit `TypedType[T]`
  exists. The operators and other methods which are commonly used in queries are added through implicit conversions
  defined in `ExtensionMethodConversions`." (`queries.md`)
- Consequence, the `===` wart: "you have to use `===` instead of `==` for comparing two values for equality and `=!=`
  instead of `!=` for inequality. This is necessary because these operators are already defined (with unsuitable
  types and semantics) on the base type `Any`" (`queries.md`). And in Slick 3 the mistake compiles silently:
  "a plain Scala `Boolean` compiles, e.g. `q.filter(_.name == "x")` (Scala `==` instead of `===`) becomes `where
  false`"; Slick 4 makes it an error: "only `Rep[Boolean]` and `Rep[Option[Boolean]]` compile"
  (`migrating-to-slick4.md` [main]).
- Records (tuples, case classes, HLists) are tied together by the `Shape` type class, with Mixed/Unpacked/Packed
  type parameters (`slick/lifted/Shape.scala` [3.6.1]). Custom record types need a hand-written `Shape`; the doc
  example `PairShape` has the signature
  `final class PairShape[Level <: ShapeLevel, M <: Pair[_, _], U <: Pair[_, _] : ClassTag, P <: Pair[_, _]](val shapes: Seq[Shape[_ <: ShapeLevel, _, _, _]]) extends MappedScalaProductShape[Level, Pair[_, _], M, U, P]`
  (`LiftedEmbedding.scala` `#recordtype1`).
- Custom scalar types: `MappedColumnType.base[Bool, Int](...)` given as an implicit (`#mappedtype`).

### c. The query's type; composition

- `Query[E, U, C[_]]`: lifted element type, plain result type, collection. "Due to the two different component types
  of a `Query` (lifted and plain, e.g. `Query[(Rep[Int], Rep[String]), (Int, String), Seq]`), the signatures for
  these methods are very complex but the semantics are essentially the same as for Scala collections." (`queries.md`)
  Doc example with annotations: `val peopleQuery: Query[People,Person,Seq] = people.filter(_.id inSet(Set(2,99,17,234)))`
  (`OrmToSlick.scala` `#slickNavigation`).
- It composes as a value. "Slick queries are composable. Subqueries can be simply composed, where the types work out,
  just like any other Scala code." with
  `val address_ids = addresses.filter(_.city === "New York City").map(_.id)` /
  `people.filter(_.id in address_ids).result // <- run as one query` (`sql-to-slick.md`, `#slickQueryCollectionSubQuery`).
- Reusable fragments are ordinary functions or extension methods, doc `#slickRelationships`:
  `implicit class PersonExtensions[C[_]](q: Query[People, Person, C]) { def withAddress = q.join(addresses).on(_.addressId === _.id) }`.
  A reusable filter is `def heavy(p: Parcels): Rep[Boolean] = p.weightGrams > 1000` (my adaptation, unchecked).
- Dynamic filters are built in: `filterOpt`, `filterIf` (`#filtering`).
- A query is a plan; nothing runs until `.result` makes a `DBIOAction` and `db.run` runs it. "They do not store
  results, only a plan of the operations that are needed to create a SQL query" (`orm-to-slick.md`).
- Limits on composition: monadic joins "Slick has to compile them down to applicative joins, which is possible in
  many useful cases but not in all of them (and there are cases where it is possible in theory but Slick cannot
  perform the required transformation yet). If a monadic join cannot be properly translated, it will fail at
  runtime." (`queries.md`). `take`/`drop` take `ConstColumn[Long]`, not any `Rep[Long]`.

### d. NULL

- Nullable column = `Option[T]`: "Nullable columns are represented by `Option[T]`" (`schemas.md`).
- Expressions keep SQL's three-valued logic, typed as `Rep[Option[Boolean]]`: "Currently all operations on Option
  values use the database's null propagation semantics which may differ from Scala's Option semantics. In
  particular, `None === None` evaluates to `None`. This behaviour may change in a future major release of Slick."
  (`schemas.md` [3.6.1])
- In a filter: "If a filter predicate has type `Rep[Option[Boolean]]` that means the database can evaluate it to
  `TRUE`, `FALSE`, or `NULL`, but `NULL` behaves like `FALSE`." (`sql-to-slick.md` [3.6.1])
- Mixed comparisons (`Rep[Option[A]] === Rep[A]`) are allowed by `OptionMapper2`; failure message is
  "Cannot perform option-mapped operation\n with type: (${P1}, ${P2}) => ${R}\n for base type: (${B1}, ${B2}) => ${BR}"
  (`slick/lifted/OptionMapper.scala` [3.6.1]).
- Aggregates: "Aggregation methods such as `max` that can return `NULL` return Options in Slick." (`sql-to-slick.md`)
- Outer joins: whole side becomes `Option` (task 3). `.?` lifts a column to its Option (`id.?` in the docs).
- Slick 4: "`None` literals in a select list: these are now written as `cast(null as <type>)`" [main].

### e. What stays unchecked until run time; comparison with the real schema

- **Nothing in the typed API compares the `Table` declarations with the database.** The declaration is taken on
  trust: "write or auto-generate a database schema description if you want Slick to type-check your queries"
  (`orm-to-slick.md`). A wrong column name or type in a hand-written `Table` is found when the SQL runs. I found no
  schema-validation call in the 3.6.1 docs (grep of `doc/paradox` for validation: none). NOT VERIFIED that none
  exists anywhere in the API.
- Ways to line them up: (1) generate the Scala from the database with `slick-codegen`, "run before every compilation
  or manually in sbt" (`code-generation.md`); (2) generate the database from the Scala with `schema.create`.
- **Compile-time database connection: removed.** The 3.6.1 manual still documents it ("You can use the `tsql`
  interpolator instead of `sql` ... In order to give the compiler access to the database, you have to provide a
  configuration that can be resolved at compile-time. This is done with the `StaticDatabaseConfig` annotation",
  `sql.md` [3.6.1]) but the feature was removed in 3.5.0: PR #2696 "Remove `tsql` interpolator, and `stripMargin`
  method for Plain SQL queries." (merged 17 Apr 2023; listed in the 3.5.0 release notes, 7 Mar 2024), commit message:
  "Remove macros from Plain SQL interpolators. This sacrifices `stripMargin` and `tsql`. The former could certainly
  be reimplemented ..., the latter might also be possible with Dotty macros. Removes StaticDatabaseConfig macros.
  This feature was only needed for tsql." https://github.com/slick/slick/pull/2696 . Confirmed: no definition of
  `tsql` in `slick/src` at v3.6.1 (grep), and the doc example is inside a comment ("Can't test this properly because
  reference.conf is not on the compiler class path"). The stale page was fixed on main by PR #3795 (merged 18 Oct
  2026): "The Plain SQL page no longer describes the type-checked `tsql` interpolator and `@StaticDatabaseConfig`,
  which were removed in Slick 3.5.0." https://github.com/slick/slick/pull/3795
- Fails at run time although it type-checks: untranslatable monadic joins (quote in c); `groupBy` without an
  aggregating `map` (#490); `returning` non-AutoInc columns ("If you ask for other columns a `SlickException` is
  thrown at runtime (unless the database actually supports it)", `queries.md`); features a profile lacks
  (capabilities; issue #516 "compile time checks for supported database features", open since 2013); mixing
  profiles ("Using it together with a different profile for queries will lead to runtime errors",
  `code-generation.md`); `==` for `===` in Slick 3 (b); all plain SQL (g); constraint violations (task 5).
- Query-to-SQL compilation itself happens at run time, per query value, unless `Compiled` (see j).

### f. The generated SQL; who controls it

- Slick's query compiler writes it; the user does not shape it beyond choosing operators and the profile. It can be
  read: `q.result.statements.head`, `q.updateStatement`, `coffees.insertStatement` (doc examples).
- Documented output (all "simplified" in the docs' own words), e.g. `select "COF_NAME", "SUP_ID", "PRICE", "SALES",
  "TOTAL" from "COFFEES" where "SUP_ID" = 101`; `... limit 5 offset 10`; aliases are generated names `x2`, `x3`:
  `select x2."COF_NAME", x3."SUP_NAME" from "COFFEES" x2 inner join "SUPPLIERS" x3 on x2."SUP_ID" = x3."SUP_ID"`.
  "Slick generates *implicit* joins in SQL (`select ... from a, b where ...`) for where possible, and *explicit*
  joins (`select ... from a join b on ...`) otherwise." (`queries.md`)
- **Nested subqueries: a long-standing, still-open problem.**
  - Issue #489 "Improve sql fusion / avoid nested selects / nested queries" (2013, closed 2015): "a simple select
    count(*) from table cant be generated using the lifted embedding. table.length generates three nested selects
    instead." szeiger, 21 Aug 2013: "I think we should consider a redesign and reimplementation of all relational
    phases in the query compiler." ijuma, 30 May 2014: "The impact of nested selects on queries in MySQL 5.5 is
    tremendous in many cases." szeiger, 22 May 2015: "Purely aliasing subqueries should be completely gone in 3.1."
    https://github.com/slick/slick/issues/489
  - Issue #3888 "Generated SQL contains unnecessary nested subqueries" (opened 19 Oct 2026 by hvesalai, open): "This
    issue tracks the cases where Slick wraps parts of a query in nested subqueries that the SQL doesn't need. The
    results are correct, but some databases plan such queries much worse than the flat equivalent (MySQL most
    visibly, also H2 and HSQLDB), and deep nesting can overflow the stack in the compiler and the SQL builder."
    Causes listed: long union chains (#3885); "With three or more `joinLeft`s, or a `joinLeft` under a union ...
    the discriminator column of an outer join cannot be dealiased in `mergeToComprehensions`, so the joins before it
    end up in a subquery" (#1413, open since 2016); aggregates without groupBy render "as a cross join of one-row
    subqueries instead of `select min(a), max(a)`" (#630). https://github.com/slick/slick/issues/3888
  - User report, Slick 2 era (Radek Tkaczyk, "The Rough Experience with Slick", scalac.io, 27 Jan 2015): generated
    SQL "Pure evil"; join test on MySQL "Lifted Embedding: 87.09 s" vs "Plain SQL: 0.10 s"; PostgreSQL "0.85 s" vs
    "0.13 s". https://scalac.io/blog/scala-slick-experience/ (quotes via page summary; predates the 3.1 rewrite)
  - Mailing list, 31 Aug 2015, Slick 3.0.1: generated query "around 12500 characters long with many sub-select
    queries", "around 200ms compared the SQL code above taking only ~5ms"; Zeiger pointed at PR #1247.
    https://groups.google.com/g/scalaquery/c/V3ul6f2TLTw
- Extension points: `SimpleFunction.unary[Date, Int]("day_of_week")`, `SimpleLiteral[java.sql.Date]("CURRENT_DATE")`
  for database functions (`#simplefunction1`, `#simpleliteral`); custom profiles/compiler phases for the rest.

### g. Dropping to hand-written SQL; what is lost

- `sql"..."`.as[T], `sqlu"..."` string interpolators; values become bind variables ("there is no danger of SQL
  injection attacks"); `#$` splices literal text. Doc `#sql`:
  `sql"""select c.name, s.name from coffees c, suppliers s where c.price < $price and s.id = c.sup_id""".as[(String, String)]`
  gives `DBIO[Seq[(String, String)]]`. Rows decode by position through `GetResult`:
  `implicit val getCoffeeResult: GetResult[Coffee] = GetResult(r => Coffee(r.<<, r.<<, r.<<, r.<<, r.<<))`
  (`doc/paradox/sql.md`, `doc/code/PlainSQL.scala` [3.6.1]).
- Result is still a `DBIOAction`, so it joins transactions and composes with typed actions: "All *Plain SQL* queries
  result in a `DBIOAction` that can be composed and run like any other action."
- Lost: all checking and all query composition. "they are still just embedded strings. If you have a syntax error in
  a statement or the types don't match up between the database and your Scala code, this cannot be detected at
  compile-time." (`sql.md` [3.6.1]). The `tsql` remedy is gone since 3.5.0 (e). Fragments combine only as strings
  (`concat`: `(sql"select * from coffees where " concat name.fold(sql"true")(name => sql"name = $name")).as[Coffee]`).
  Also lost: profile portability, and the effect type is not inferred from the statement (NOT VERIFIED: which Effect
  a `sql` action carries).
- Lower still: `SimpleDBIO[Boolean](_.connection.getAutoCommit)` gives the raw JDBC connection (`dbio.md`).

### h. Testing without a database

- Not done: there is no pure interpreter or mock backend in the docs. The standard practice is a real embedded
  database, usually in-memory H2. Slick's own docs and getting-started sample do exactly this: "this project uses an
  embedded in-memory H2 database, so no database installation or configuration is required" (`gettingstarted.md`
  [3.6.1]); "connecting to a new, empty, in-memory H2 database called `test1` and keep it resident until the JVM
  ends (`DB_CLOSE_DELAY=-1`, which is H2 specific)" (`database.md`).
- Swapping the database for tests relies on profile abstraction: `DatabaseConfig` "allows you to configure a Slick
  profile plus a matching `Database` together. This makes it easy to abstract over different kinds of database
  systems by simply changing a configuration file." (`database.md` [3.6.1]); the multi-db sample runs "the same code
  on both, H2 and SQLite". The cost is that H2 then stands in for the production database with different SQL
  (the generated SQL differs per profile; e.g. upsert is `merge into` on H2 and two statements on PostgreSQL, task 5).
- What can be checked with no database: the SQL text, via `.result.statements` (the doc examples print these).
- "Slick TestKit" is for profile authors, not application tests: "When you write your own database profile for
  Slick, you need a way to run all the standard unit tests on it" (`testkit.md` [3.6.1]).
- Community practice (H2 vs Testcontainers for Slick apps): NOT VERIFIED from a primary source; a search found only
  a mailing-list thread title, "Testing - Using Postgres in Prod, but H2 in Test"
  (https://groups.google.com/g/scalaquery/c/dq1vp4Zv_zk), not read.

### i. Transactions and effects in types

- Everything runnable is a `DBIOAction[+R, +S <: NoStream, -E <: Effect]` (`slick/dbio/DBIOAction.scala` [3.6.1]):
  R result, S streaming or not, E a phantom effect. Aliases `DBIO[R]` and `StreamingDBIO[R, T]` "omit the optional
  *effect types*" (`dbio.md`).
- Effects: `Read`, `Write`, `Schema`, `Transactional`, combined by intersection. Scaladoc (`slick/dbio/Effect.scala`
  [3.6.1]): "A phantom type for annotating DBIOActions with specific effects (e.g. `Write` or `Transactional`).
  Effects can be composed through intersection types (e.g. `Write with Transactional`. The standard Slick back-ends
  do not restrict the evaluation of actions based on effects but they can be used in user-level code (e.g. for
  ensuring that all writes go to a master database but reads can also be performed by a slave)." So they inform, and
  nothing enforces them by default. Example in an error message in the docs:
  `slick.sql.FixedSqlStreamingAction[Seq[String],String,slick.dbio.Effect.Read]` (`introduction.md`).
- A transaction is a combinator on the value: `.transactionally` returns `DBIOAction[R, S, E with Transactional]`.
  "Without it, all database actions run in auto-commit mode." Nested: "An actual database transaction is only created
  and committed or rolled back for the outermost `transactionally` action. Nested `transactionally` actions simply
  execute inside the existing transaction without additional savepoints." (`dbio.md`). Whether code *is* inside a
  transaction is not required by any type (an action needing one cannot demand it): NOT VERIFIED as a documented
  statement; it follows from E being contravariant and unenforced.
- Running: 3.x `db.run(a): Future[R]`, `db.stream(a)`: Reactive Streams `DatabasePublisher[T]`; `map`/`flatMap` on
  DBIO need an implicit `ExecutionContext`. Errors are untyped `Throwable`s inside the Future/`asTry`.
- 4.0 RC: "`slick.future.Database` ... `scala.concurrent.Future`", "`slick.cats.Database` ... `cats.effect.IO` ...
  `fs2.Stream[IO, T]`", "`slick.zio.Database` ... `zio.Task` ... `ZStream`"; "`map`/`flatMap` on `DBIOAction` ... no
  EC parameter"; "if the fiber running a `.transactionally` block is cancelled the transaction is rolled back
  automatically" (`migrating-to-slick4.md` [main]; PR #3542).

### j. Error messages and compile times

- The library's own implicit-not-found text (`slick/lifted/Shape.scala` [3.6.1]): "No matching Shape found. Slick
  does not know how to map the given types. Possible causes: T in Table[T] does not match your * projection, you use
  an unsupported type in a Query (e.g. scala List), or you forgot to import a driver api into scope." One message
  for three unrelated causes, and it does not say which column is wrong.
- The docs' own showcase of a type error is three lines of path-dependent names: "type mismatch; found :
  slick.jdbc.H2Profile.StreamingProfileAction[Seq[String],String,slick.dbio.Effect.Read] (which expands to)
  slick.sql.FixedSqlStreamingAction[Seq[String],String,slick.dbio.Effect.Read] required:
  slick.dbio.DBIOAction[Seq[Double],slick.dbio.NoStream,Nothing]" (`introduction.md` [3.6.1]).
- Users (Scala Users forum thread "Using Slick 3.2.0 provides classic example of why 'implicit' drives people out of
  Scala", started 26 Mar 2017): virus_dave, 26 May 2017: "Type errors are unintelligible", "Implicit resolution
  failures are unintelligible", "Compile times start being measured in multi-digit minutes"; danarmak, 24 May 2017:
  "it's path dependent types, and it's caused by Slick's bad design, not by Scala."
  https://users.scala-lang.org/t/using-slick-3-2-0-provides-classic-example-of-why-implicit-drives-people-out-of-scala/297
  (quotes via page summary; opinions from 2017, Slick 3.2).
- 22 columns: "You have a table with more than 22 fields, and the Scala 2 compiler has told you: `too many elements
  for tuple: 23, allowed: 22`" ... "Switch from using a tuple in your default projection to using an HList."
  `def * = (id :: name /* as many as you like... */ :: HNil).mapTo[Row]` (`cookbook.md`, `Cookbook.scala` [3.6.1]).
  Codegen does this itself "Since Slick 3.3". Still a limit on Scala 3: issue #3051 "Support >22-column tuple
  projections on Scala 3 (*: tuple shapes) without HList", open since 18 Oct 2024.
  https://github.com/slick/slick/issues/3051
- Scala compile time of wide HList tables: a search result (not opened) names Scala issue SI-8478 "Slow, exponential
  compile times for HLists > 200 elements" (2014). NOT VERIFIED: I did not read it, and found no current benchmark.
- Run-time query compilation cost (distinct from scalac time): "Query compilation can be expensive. We can use the
  `Compiled` construct to avoid re-compiling queries. However, it can also be easy to accidentally forget to use this
  construct or revert its usage. When this happens in a high-traffic deployment, query times and CPU usage can
  increase drastically." (`cookbook.md` [3.6.1]). scalac.io 2015: one `IN` query "took about 20 ms on average to
  compile" (Slick 2).
- Run-time compiler errors are worse than compile-time ones: #490 (task 4), `SlickException` texts about internal
  symbols.

### k. What users and authors would do differently

- Authors, on the query compiler: szeiger 2013 (#489): "I think we should consider a redesign and reimplementation
  of all relational phases in the query compiler. With the experience that we have now and the fully typed ASTs, I
  think we can come up with a much simpler scheme that is easier to maintain." That rewrite shipped in 3.1; the
  residue is #3888 (2026).
- Authors, on priorities (#489, 30 May 2014): cvogt: "It should be at least be number 3 on the list though in my
  opinion, it's probably even more important than nested Options in practice."; "I know Typesafe want to put Slick
  in its async portfolio asap, but maybe we can make a case to do that second or third."
- Current maintainers' choices that read as corrections: `==` no longer compiles in filters (Slick 4); the
  `ExecutionContext` parameter on DBIO combinators removed; "`AsyncExecutor` removed — the bespoke thread-pool
  abstraction and its intricate `minThreads == maxThreads == maxConnections` constraint are gone" (PR #3542); infix
  method style dropped from docs for Scala 3.4+ (`migrating-to-slick4.md`); `tsql` dropped rather than ported.
- The Option semantics are flagged as provisional by the docs themselves: "This behaviour may change in a future
  major release of Slick." (`schemas.md`)
- Maintenance: nafg, 2 Nov 2017 (Scala Users thread above): "like any project without a maintainer, the execution is
  lagging far behind the vision." and "It's too bad Lightbend had to take Stefan off it."
- A competitor's view (Quill docs, "Quill vs. Slick", written against Slick 3.1; treat as partisan): "Slick requires
  explicit type definition to map the database model to lifted values"; "The query definition also requires special
  equality operators and usage of `Rep` for composable queries."; "It is common to have to write plain SQL statements
  when a feature is not supported by Slick." https://zio.dev/zio-quill/quill-vs-slick/ (quotes via page summary)
- A design retrospective talk or post by Stefan Zeiger or Christopher Vogt stating regrets: NOT VERIFIED. Two
  searches found only their 2013-2015 introductory decks on scala-slick.org/talks (not read).

## Not verified / gaps

- No snippet was compiled; the FK on an `Option` column and the `Option`/non-`Option` join condition are the least
  certain.
- Rendered scala-slick.org pages not fetched (read the markdown source at the release tag instead).
- No author retrospective found (k). No current scalac compile-time benchmark found (j); SI-8478 not read.
- Whether any schema-validation helper exists outside the docs (e). Which `Effect` plain SQL actions carry (g).
- Community testing practice beyond Slick's own H2 examples (h).
- scalac.io, Scala Users and Quill quotes came through a page-summarising fetch, so re-check their exact wording
  before publishing; the GitHub and repo quotes were read directly.
- PostgreSQL SQLState for unique violation not looked up.
