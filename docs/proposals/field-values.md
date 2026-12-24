# A field as a value

SW-7788. A paper; stages 1 and 2 were built after it (§8). Each claim is marked **[run]**
(tried on 24 Dec 2026 with the batch 12 compiler and its own std; the
files are in [`field-values/`](field-values/)), **[read]** or **[guess]**.

## 1. The page that stands alone

**The problem.** Three places want to name a field of a record and also
read it: a database column (`Parcels.owner`, typed-database.md §7), a
form's input (its name and its present value), and a problem's `at` (the
400 of every-refusal.md says `"at": "weight_g.grams"`, and a page must
find the input that belongs to). Today a field's name is text in the
type's description and its getter is `.owner`, and nothing ties them. A
column written by hand,
`{ name = "owner", get = .sender }`, checks **[run: byhand.sw]**: the
wrong getter of the same type goes unseen, and so does a misspelt name.

**The change.** One type in std, `Field r a`: a field of `r` that holds
an `a`. It carries the field's place in the record, its name as written
in the source, and its getter. A user never builds one from parts. Where
a `Field r a` is expected, the getter section they already write,
`.owner`, is one:

```
Parcels.all |> .where (.owner) (Is owner) |> .orderBy (.id)     -- a column
Form.text (.owner) parcel                                       -- a form's input
refusals.at (.weight.grams)                                     -- a problem's place
```

**What it should do.** No line per field, in any of the three places
(pipes.sw has one per column today). A name can't be misspelt, because it
is never written as text; a name can't be paired with the wrong getter,
because both come from the one `.owner`. Renaming a field is a compile
error at each use, not a column that silently reads `null`.

## 2. Three ways to get it

| | What the user writes | What it takes | What goes wrong |
|---|---|---|---|
| **A. A library function**, today | `def Parcel.owner': Field Parcel Text := Field.of Parcel Text "owner"`, once per field | nothing: 35 lines of std **[run: field.sw]** | below |
| **B. The mark writes them** | nothing; `@[json]` or `@[row]` gives `Parcel.fields.owner` | declaring-marks.md's generation, plus one definition per field | only marked types; a second mark on the type must not write them twice; every record gains a namespace of names |
| **C. A section is a field** (recommended) | `.owner` where a `Field r a` is expected | one elaboration rule, and `Field` known to the elaborator | §4 |

**A works today, and shows the limit of a library.** `Field.of` looks the
name up in the type's description and needs an `auto` proof that it is
there with the shape of `a`. All **[run]**:

- `Field.of Parcel Text "ownr"` and `Field.of Parcel SafeNat "owner"` are
  refused when compiled (`E-AUTO-FALSE`, "… is false, so `Field.of` can't
  be called"). The message shows the lookup, not "no field `ownr`".
- A field of a field composes: `Parcel.weight'.then (Field.of Weight
  SafeNat "grams")` has `at` equal to `weight_g.grams`, and reads 1200.
- An optional field is a `Field Parcel (Option Text)`; asking for it as
  `Text` is refused.
- The three uses run: `owner = "ada"`, `<input name="weight_g.grams"
  value=1200>`, and the problem at `weight_g.grams` found in a list.

What A can't do: the name is text, and it is the *format's* name
(`"weight_g"`; the source's `"weight"` is refused), so the user must know
the renaming; the definition's own name is unchecked (`Parcel.owner' :=
Field.of Parcel Text "sender"` checks); the getter goes by way of the
whole record's data, since a description has no getter per field
**[read: `Described`]**; and it is still a line per field. Two different
types of one shape are told apart only as far as shapes are: a
`Field Van Text` for a field of a one-constructor `Owner` holding text is
refused, as is a record of the same fields under another name **[run]**.

**B** gives the right values but ties them to marks, and a plain record
used in a form has none. It also waits for declaring-marks.md to be built.

## 3. The types, for C

```
--| A field of `r` holding an `a`: the steps to it from `r`, outermost
--| first, and the way to read it.
type Field (r: Type) (a: Type) = { steps: List Field.Step, get: r → a }
--| One step: the field's place among its record's fields, and its name
--| as the source writes it.
type Field.Step = { place: Nat, name: Text }
```

The rule: a section made only of field reads, `.f` or `.f.g`, whose
expected type is `Field r a`, elaborates to the record above, with `get`
the function the section is today. Nothing else changes: at a function
type the section is still a function. `Field.of`'s check isn't needed,
since the elaborator has just resolved the field.

A format's own name comes from its own description, by place:
`field.nameIn (Json.shapeOf Parcel)` is `weight_g`, and with declared
marks `Sql.Row`'s description gives the column **[guess: each mark has
its own `described`, declaring-marks.md §1]**. So `@[json.name]` and
`@[row.name]` can differ and the field value doesn't choose between them.
The source name in the step is for messages.

## 4. What can go wrong

| Case | A, today | C |
|---|---|---|
| A nested field | `.then`, run | `.weight.grams`: two steps |
| An optional one | a `Field r (Option a)`, run | the same. Through an option (`.note` then a field inside) is not a field: there may be no value. Refused; a library may offer `field.each` |
| Renamed with `@[json.name]` | the user writes the format's name | never written; each format asks by place |
| A union's constructor's field | refused: `Field.of` reads only records **[read: its lookup matches `SRecord` alone; not run]** | a *shared* field (every constructor has it, `docs/syntax.md` "Shared fields") is a getter, so allowed, with a place per constructor: wanted? **[guess: no; refuse, since a column or an input belongs to one record]** |
| A method, `.seatId`, not a field | can't be named | refused at the section: "`seatId` is a function of `Pass`, not a field" |
| A field holding a proof, or depending on an earlier field | not in the description | refused, as the mark refuses it |

Two costs of C. `Field` becomes a type the elaborator knows by name, as
it knows `Described` for marks. And a reader sees `.owner` meaning two
things by context; the error when it is used wrongly today is already
clear ("this is a function, but the expected type is `Field Parcel
Text`" **[run: section.sw.txt]**), and becomes the feature.

## 5. Stages

1. `Field`, `Field.Step`, `nameIn`, `then` in std, with `Field.of` as
   the only way to make one. Usable at once by the 400's `at`.
2. The section rule. Then `Field.of` goes, or stays for text that
   arrives at run time.
3. Uses: pipe queries (typed-database.md T4), forms when they exist.

## 6. Questions for Matt

Only one changes what is built next.

1. **Is a getter section a field where one is expected (C)?** It is an
   elaboration rule in the core language, so it is his. Recommended: yes.
   If no, B with the marks is next best, and pipe queries wait for
   declaring-marks.md; A alone is too weak to build queries on.

Not asked: stage 1 can be built either way, and nothing needs it until
pipe queries (T4) or forms are scheduled, so the orchestrator may leave
all of this until then.

## 7. Findings

- `E-AUTO-FALSE` for a lookup that fails prints the whole expression. A
  function could give its own words for a failed `auto` condition
  **[guess: no such attribute exists; not searched]**.
- `def x := e` without a type is a parse error **[run]**, so each field
  value in A states its type twice.

## 8. As built (24 Dec 2026, D4204 provisional)

Stages 1 and 2 are built; this section says where they differ from the
sketch above. All **[run]** with the lane's compiler.

- **The name is `FieldOf`.** `Field` is taken in std by the algebra's
  interface (`Ring/Field.sw`). `FieldOf Parcel Text` reads as "a field of
  `Parcel` holding `Text`".
- **A field carries its setter and three proofs**, not only a getter:
  `{ steps, get, put, putGet, getPut, putPut }`. `Sql.Column` already
  needs `put` (`set`, `change`), and the proofs are the evidence the
  kernel can check: `get` and `put` are of one field. Each is
  `byComputing` (a record that holds its own type has no eta, so its
  `getPut` matches the record first). What the kernel can't check is that
  the *name* is that field's: it is text the compiler writes from the
  declaration it has just resolved the getter in, as a derived
  description's names are.
- **`place` counts the fields that hold data**, so it is the place in a
  description, which leaves proof fields out. `field.namesIn (Json.shapeOf
  Parcel)` gives `["weight_g", "grams"]` for `.weight.grams`.
- **The rule** is in `crates/elab/src/field_value.rs`: a section of field
  reads whose expected type is `Std.FieldOf r a` is elaborated as the
  record literal a user could write (one step), or `FieldOf.then` of the
  steps. No kernel term is built by hand. Where the type is `FieldOf` but
  `r` isn't known yet the section waits, as a section waits for its
  argument's type. Where the expected type is a function type or unknown,
  nothing changes. `Field.of` was not built: nothing needs it.
- **Refused**: a name that isn't a field (at any step, with "did you
  mean"), a function called with a dot, a section with arguments, a proof
  field, a `new` type's `.value`, a type that isn't a record (shared
  fields of a union included), all `E-NOT-A-FIELD`; a field of
  the wrong type, `E-TYPE-MISMATCH`; a field a later field's type
  mentions, `E-RECORD-UPDATE`. A library that wants only a record's own
  field asks `[auto plain: field.steps.length = 1]` (`E-AUTO-FALSE`).

**The Sql library with columns as fields** ([`sql-columns.sw`](field-values/sql-columns.sw),
a cut-down copy of the types; `Std.Sql` is unchanged):

```
-- before: one per column, eleven in the parcel service
def Parcels.owner: Sql.Column Parcel Text := { name = "owner", get = .owner, put = r x => { r | owner = x } }
… |> .where (Parcels.owner.is owner) |> .orderBy Parcels.id

-- after: none
Parcels.table.all |> .where (.owner) (Test.is owner) |> .orderBy (.id)
Parcels.table.all |> .whereIs (.owner) owner |> .orderBy (.id)
Parcels.table.all |> .where (Sql.is (.owner) owner)          -- conditions.sw.txt
```

`.where (.owner.is owner)` can't be typed: the section's expected type is
a condition, not a field, so there is nothing to say `.owner` is the field
and `.is` a call on it ([`conditions.sw.txt`](field-values/conditions.sw.txt)).
What the library would change: every `column: Sql.Column row a` parameter
becomes `field: FieldOf row a` (with the `plain` condition), and
`Sql.Column` goes; a column's name is the field's unless the table lists
another for it (`renamed = [(3, "weight_g")]` in the probe, by place; a
mark `@[sql.name "weight_g"]` on the field would be the same list written
at the declaration, once declared marks exist); `Sql.Shape.with` takes the
field (`.with (.id)`); and `Sql.Table.whole`, which exists to catch a
column reading the wrong field, has less to catch, since a field's getter
and name can't disagree (below).

**A field can't be built by hand (the review's finding 3, SW-8022).**
`FieldOf` was first a plain record, so `{ honest | steps = [{ place = 1,
name = "sender" }] }` checked. Making it `abstract` would stop that at a
cost that isn't paid ([`abstract-cost/`](field-values/abstract-cost/), a
two-namespace project, **[run]** on batch 34's compiler): every function
of an abstract type's home is sealed, so `owner.read p = p.owner` for a
variable `p` is `E-REFL`, and the home can't state the lemma, one per
field of every record. What is built is the stamp of
[computing-through-abstract.md](computing-through-abstract.md) (SW-8036,
option 0): `FieldOf` stays an ordinary record with one more field,
`genuine: FieldOf.Genuine r a steps get put`, of an abstract type with one
constructor. The compiler's rule writes the stamp for a section;
`FieldOf.then` gets its own from `FieldOf.Genuine.then`, the home's one
function. **[run]**: reads, puts and names compute by `byComputing` on a
variable record (`examples/accept/field-value.sw`), and five forgeries are
refused (`examples/reject/field-value-forged-*.sw`): an update of `steps`
and a field value of `.steps` (`E-RECORD-UPDATE`), another field's stamp
(`E-TYPE-MISMATCH`), the constructor by hand and a `match` on a stamp
(`E-ABSTRACT`). No theorem of the library shows the stamp's constructor,
so the unifier has nothing to fill one in from (that note's finding 1).

## 9. Std.Sql taking fields: the places (SW-8021, before the library changes)

[`parcel-service-with-fields.sw.txt`](field-values/parcel-service-with-fields.sw.txt)
is the parcel service written the new way, a page to read.
[`sql-places.sw`](field-values/sql-places.sw) has every place the library
takes a column, on a cut-down copy of its types, **[run]**: the shape's
`.with (.id)`, a link's two columns, keys and uniqueness, the made
column (`made = Some (.id)`), `.where`, `.whereIs`, `.orderBy`, a join's
sides (`Sql.ofLeft (.name)`), totals, changes, a condition alone in a
theorem's statement, and a law applied to a field
(`isSound (.owner) owner parcel holds`). All of them give the section a
record to be a field of, some only after waiting for a later argument or
the expected type. A statement about a condition still computes through
the field on a variable row (`holds` is `False = True` in the `Some` case
with no rewriting).

- **A condition is read in one place.** `Sql.Test a` is a test of one
  value (`Sql.is x`, `Sql.atLeast x`, `Sql.isNull`, `test.not`), and
  `test.on field` is the `Sql.Condition row`. `.where field test`,
  `.whereIs field x` and a table's `set` and `delete` all go through
  `on`, so D4210's other reading (`Sql.is (.owner) owner`) is a change to
  that one function's name and argument order.
- **What needs more than the field.**
  1. *A one-step condition can't be asked for.* The sketch gave each
     function `[auto plain: field.steps.length = 1]`. Where the section
     waits for its record (the shape's `.with (.id)`, `Sql.to (.owner)
     "eve"` in a list of changes) the automatic argument is decided before
     the section is, and is `E-AUTO-STUCK`
     ([`sql-places-one-step.sw.txt`](field-values/sql-places-one-step.sw.txt)).
     So the library asks no condition: a column's name is its field's
     steps joined with `.`, which for a record's own field is the field's
     name, and for `.weight.grams` is `weight.grams`, a name no table
     has, so the database refuses the statement. A nested record
     isn't `Sql.Stored`, so no table's shape can hold one today. The gap
     in the compiler (an automatic argument that mentions a waiting
     section should wait too) is worth its own ticket.
  2. *A column of a joined table* is not a field of the join's row: a
     left join's right side is an `Option`. It stays a function round the
     field, `Sql.ofLeft (.due)`, `Sql.ofRight (.name)`, `Sql.ifAny
     (.name)`.
  3. *An order that isn't one field ascending* keeps `Sql.Order`:
     `.orderBy (.grams)` for the common case, `.orderByThe
     (Sql.descending (.grams))` and `.orderByThe Sql.byKey.ascending` for
     the rest.
  4. *A column whose name isn't the field's.* Neither service has one
     (all 21 declared columns are named as their fields). Nothing is
     built for it: a condition is made from the field alone, with no
     table to ask, so a table's list of other names couldn't reach it. It
     wants a mark on the field, once declared marks exist.
**As built (SW-8021).** `Std.Sql` takes the field wherever a program
named a column, and the parcel examples, the trial's service
(`docs/reviews/library-loans`) and the library's own tests declare none.

| Was | Is |
| --- | --- |
| `def Parcels.owner: Sql.Column Parcel Text := { name = "owner", get = .owner, put = … }` | nothing |
| `.with Parcels.id` (a table's shape) | `.with (.id)` |
| `Parcels.id.unique`, `Parcels.courier.field` | `Sql.unique (.id)`, `Sql.field (.courier)` |
| `.where (Parcels.owner.is owner)` | `.whereIs (.owner) owner`, or `.where (.owner) (Sql.is owner)` |
| `.where Loans.returned.isNull` | `.where (.returned) Sql.isNull` |
| `.where (Loans.due.atLeast today).not` | `.where (.due) (Sql.atLeast today).not` |
| `(Loans.id.is loan).and Loans.returned.isNull` | `((Sql.is loan).on (.id)).and (Sql.isNull.on (.returned))`, passed to `.whereThat` |
| `.orderBy Parcels.grams.ascending` | `.orderBy (.grams)` |
| `.orderBy Parcels.grams.descending`, `.orderBy Sql.byKey.ascending` | `.ordered (Sql.descending (.grams))`, `.ordered Sql.byKey.ascending` |
| `Parcels.grams.expr.sumOrZero`, `.with Loans.id.expr` | `(Sql.the (.grams)).sumOrZero`, `.with (Sql.the (.id))` |
| `Loans.due.ofLeft`, `Readers.name.ofRight`, `.ifAny` | `Sql.ofLeft (.due)`, `Sql.ofRight (.name)`, `Sql.ifAny (.name)` |
| `Parcels.delivered.to True` | `Sql.to (.delivered) True` |
| `Sql.Column.isSound Parcels.owner owner parcel …` | `Sql.isSound (.owner) owner parcel …` |
| `table.makes Parcels.id`, `made = Some Parcels.id` | `table.makes (.id)`, `made = Some (Sql.column (.id))` |

- `Sql.Test a` (in `Sql/Sql.sw`) is a test of one value, and
  `Sql.Test.on` the one place a test and a field become a
  `Sql.Condition`. `where field test` is `whereThat (test.on field)`, so
  the laws about `whereThat` (`Sql.Query.whereSound` and the rest) apply
  to it by computing. A table's `set` and `delete` take the condition.
- "At least" and "at most" are `Sql.atLeast` and `Sql.atMost`, for a
  column and for a total alike: `having` takes a `Sql.Test Int` of the
  total (SW-8024), so there is one pair of names.
- `Sql.Column` stays as what the library holds, since a join's side and a
  written statement's answer have columns that are no field of the row;
  `Sql.column (.id)` is the column a field is, and
  `Sql.Shape.withColumn` adds one to a shape for a written statement
  (`Sql/Written.sw`). A program has no reason to write a `Sql.Column`.
- The library's example table (`Sql.Example.table`) and the tables of
  its PostgreSQL tests had pairs and bare numbers for rows; they are
  records now, since a column is a field.
- Whether `.weight.grams` can reach a database: it can, and what
  reaches it is consistent ([`sql-nested-field.sw`](field-values/sql-nested-field.sw),
  **[run]**). A shape may make a nested record from flat columns,
  `Sql.Shape.of ((id grams: Nat) => { id, weight = { grams } }) |> .with
  (.id) |> .with (.weight.grams)`, and `whole` holds for it. The column
  is then called `weight.grams` in every statement, the select list and
  a condition alike, since both names come from `Sql.column`; so a proof
  on the model and the server's answer agree when the database's column
  has that name (legal in PostgreSQL, quoted as the library quotes every
  name), and when it hasn't, `Sql.Table.faults` reports it as it reports
  any column the schema doesn't have. A nested field the shape *doesn't*
  list (a condition on `.weight.grams` with no such column) needs a row
  type with a field outside the shape, which `whole` refuses. So there
  is no hole, and nothing was added to refuse it.

- **The measure.** Lines of column declarations, before and after: the
  parcel service (`examples/accept/sql-service.sw`) 14 to 0, the trial's
  service (`Village/Tables.sw`) 11 to 0, `sql-parcels.sw` 14 to 0,
  `sql-made-keys.sw` (part of `sql-parcels.sw` since SW-8025) 6 to 0. Other lines change in place, one for one.


## 10. Describing a table with fields only (SW-8096)

Four things were tried, each in a small file first.

- **One way to hand over a field.** A record field can't take `(.id)`
  where its type isn't a `FieldOf`: `key: Sql.Unique row` forgets the
  column's type, and a field `key: FieldOf row k` would put `k` among
  the table's type parameters. A function's parameter can, so a table is
  made by a function: `Sql.table "jobs" (.jobs) shape (whole := job =>
  byComputing) (key := (.id))`, then `.withUnique (.code)`, `.withMade
  (.id)`, `.withReference link`, `.withReferrer link`; a link by
  `Sql.link "charges" (.charges) (.job) "jobs" (.jobs) (.id)`. A program
  no longer writes `Sql.unique`, `Sql.field` or `Sql.column`. The record
  `Sql.Table` is unchanged, for a model that is no record (the library's
  own example table is a list) or a key of several columns, so nothing a
  table accepted is refused.
- **Where the rows are.** `rows`, `put` and `stored` together are a field
  of the model: its getter, its setter and its law `putGet`. So the
  model's field, `(.jobs)`, replaces the three, and `stored` is no longer
  written.
- **A link from its two tables: a cycle.** Each table is defined with the
  link (the holder checks `Missing`, the target `StillUsed`), so the link
  can't be defined with either table. The smallest repetition is what the
  link has now: each table's name and the model's field of its rows, once
  more than the tables say them.
- **`whole` without writing it: not as the language is.** An automatic
  argument doesn't decide a `∀`: for a correct shape the call is refused
  with E-AUTO-NONE, "no way to decide `∀ (r: Job) => _ ((.id).get r)
  ((.bike).get r) ((.owner).get r) ((.done).get r) = r`". A default
  (`whole := r => byComputing`, on the record's field or the function's
  parameter) is refused where it is declared: "a default must work for
  any values of the earlier parameters". It would take the compiler
  trying `r => byComputing` for an automatic `∀ … = …` (a language
  change, not made here). So `whole` is still written. (Since SW-8113 it
  isn't: the library asks for it as `Sql.Shape.Whole`, whose
  decision `Sql.Shape.decWhole` compares by computing.)
- **`set` and `delete` as `where`.** `table.set changes (.id) (Sql.is
  id)` and `table.delete (.id) (Sql.is id)`; the forms that take a
  condition are `setThat` and `deleteThat`, as `whereThat` is, and the
  laws are about those.

**The messages.** Two columns swapped: the same before and after, at
`whole`: "`byComputing` can't prove this: `{ job | bike = job.owner,
owner = job.bike }` and `job` aren't equal". A column left out: before,
in the record, E-TYPE-MISMATCH at the shape, "expected `Sql.Shape Job
Job`, but this has type `Sql.Shape Job ((done: Bool) → _)`"; after, in
the call, E-NOT-A-FIELD at the key, "`.id` can't be a field here: a
field of `(done: Bool) → _` is expected, which is not a record". The new
one still names the missing column and is less clear. The cause is the
order a call is elaborated in: the shape is read before the result type
`Sql.Table Shop Job` has said what the row is, so the row is taken from
the shape's unfinished function. Giving the shape a definition of its
own with its type (`def Jobs.shape: Sql.Shape Job Job := …`) gives the
old message.

**The measure.** Lines of table and link declarations, before and after:
the guide's workshop 33 to 20, `sql-service.sw` 58 to 36, `sql-parcels.sw`
71 to 49, `sql-made-keys.sw` 34 to 21, the trial's `Tables.sw` 53 to 30
(counted by script, as the formatter leaves them).
