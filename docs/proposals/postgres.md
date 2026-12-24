# A Postgres client in Stitchwort, and the `Sql` ability

**Status:** 23 December 2026, SW-7671; §5 corrected 24 December (SW-7857)
after its transactions were tried in a small service,
[SW-7851](../reviews/SW-7851-typed-database-probe.md) ("the probe"), and §3,
§5 and §9 (SW-7862) after the client's conversation was tried against a
pretend server and PostgreSQL 18.7, [SW-7860](../reviews/SW-7860-postgres-session-probe.md) ("the session probe"). A paper
lane: nothing in the compiler or std changed. It is built after the first milestone (JSON over HTTP in,
JSON over HTTP out); its job now is that nothing built before it has to be
redone, and that we know its size. Follows host-abilities.md §5.4 (D4174:
network connections first, protocols in Stitchwort) and
deriving-from-shape.md (D4169, D4171: libraries work from a description of
a type, with marks of their own).

How claims are marked: **[run]** checked or run today with the compiler of
tonight's `main`, on the samples in [postgres/](postgres/); **[web]** read
today on the page cited (through a summarising fetch: spot-check a quote
before repeating it in public); **[guess]** my reasoning or estimate, not
run and not read; **[run, session]** in the session probe; **[real]** the
same, seen from PostgreSQL 18.7.

## 0. The page that stands alone

**The problem.** A service keeps its data in a database across a network.
With no user native code (D4168) and sockets as the basic operation
(D4174), the database client is ours to write, in Stitchwort, over `Net`.
Three things about it have to be settled before the pieces under it are
built (bytes, `Net`, the marks, the clock), or those get rebuilt: what a
program writes, what the network layer must offer, and how a row becomes a
record. And one thing has to be true by construction rather than by care:
no value from a request can ever become part of a statement's text.

**What you'd write.** [not run: the literal form and the `row` mark don't
exist; the same program written out by hand is
[postgres/parcels/](postgres/parcels/) and passes its tests **[run]**]

```
@[row]
type Parcel = { owner: Text, postcode: Text, grams: Nat, pence: Nat }

def Parcels.inSql (prog: () → {Parcels | e} a): {Sql, Fail | e} a :=
  handle prog() with
    | return result => result
    | Parcels.find id, resume =>
      resume (Sql.query "select ${Sql.columns Parcel} from parcels where id = ${id.value}").head
    | Parcels.insert parcel, resume => …

-- one transaction a request, in the framework's runner
Sql.transaction (() => routes request)
```

The text in quotes is not a `Text`. Checked against the type
`Sql.Statement`, a literal becomes a statement: its fixed text, with `$1`
where each `${…}` stood, and the values beside it. The server receives the
two apart (`select owner, postcode, grams, pence from parcels where id =
$1`, and the value). `Sql.Statement` is an abstract type with no function
from `Text`, so a statement's text is always text that was typed into the
source. A postcode of `'); drop table parcels; --` is stored as that
postcode **[run]**.

**The recommendation.**

1. *Statements are literals with holes, of an abstract type.* Injection is
   then a type error, not a review comment: `Sql.execute "… '${postcode}'"`
   where a `Text` was built first is `E-TYPE-MISMATCH`, and building or
   editing a statement by hand is `E-ABSTRACT` **[run]**. This needs one
   small language feature (question 1); without it the door stays open
   through one function.
2. *The extended query protocol only* (Parse, Bind, Execute, Sync, sent as
   one write), with every value as text. The simple protocol can't carry
   parameters and accepts several statements in a string; Parse refuses a
   second statement **[web]**, which is a second wall behind the types.
3. *`Sql` is an ordinary ability*; `Sql.transaction` is a scope that
   commits when its work returns. Work that throws, fails or is dropped
   never commits: the handler rolls it back before the connection is used
   for anything else **[real]**.
4. *Rows become records through a `row` mark* (`attribute row derives
   Sql.Record`), by column name. Numbers are read from their digits, so
   nothing is rounded; a null is read only by an `Option`.
5. *One connection or a pool is the handler's business.* The ability names
   no connection, so the same program runs on one connection per worker or
   on a pool once there is a concurrency model to build one with.
6. *Statements are checked against the schema by a command, later*, from a
   snapshot kept in the repository: no database at build time.
7. *The fake knows the protocol's behaviour, not SQL.* Applications fake
   their own storage ability (`Parcels` in memory), as layered.sw does.

**The cost.** About 1,700 lines of Stitchwort in all **[guess]**, of which
about 800 are the protocol itself (the sample's 14 message kinds, with
tests and proofs, are 234 lines **[run]**); 23 to 36 lane-hours over six
stages (§10), the first three of which (10 to 16 hours) put the parcels in
a real Postgres. What must be right *before* then is short, and is §9:
three additions to `Net`, the bytes type's slices and UTF-8, a clock finer
than milliseconds, and the decision on literals.

**Questions for Matt** (§11): the literal form (language); whether the
first database stage includes TLS; whether to build the schema check.

## 1. What we have, and what the samples show

| Sample | What it is | Result |
|---|---|---|
| [postgres/wire.sw](postgres/wire.sw) | Seven messages a client sends and seven a server sends, written and read as bytes; a decoder that waits for the rest of a message cut short | 9 tests pass **[run]** |
| the same file | `Frame.decodeEncode`: any frame whose length fits four bytes is read back from its bytes, whatever follows them; `bigEndianRoundTrip`: a number that fits in `width` bytes is read back | proved **[run]** |
| [postgres/parcels/src/Pg/Statement.sw](postgres/parcels/src/Pg/Statement.sw) | The abstract `Statement`, `Column` (a type as a parameter and a column) and `Record` (what the `row` mark gives) | checks **[run]** |
| [postgres/parcels/src/Pg.sw](postgres/parcels/src/Pg.sw) | The `Sql` ability, `Sql.query`, `Sql.transaction`, `Sql.fake` | checks **[run]** |
| [postgres/parcels/src/Parcels.sw](postgres/parcels/src/Parcels.sw) | layered.sw's `Parcels` ability as two statements, on the fake | 5 tests pass **[run]** |
| [postgres/parcels/refused.sw](postgres/parcels/refused.sw) | Three ways to get data into a statement's text, and the one left | 3 refused, 1 accepted **[run]** |

Run them from `docs/proposals/postgres`: `stitchwort test wire.sw`, and in
`parcels`, `stitchwort test Parcels`.

The documentation prints no byte dumps of messages **[web: the protocol
chapter has none]**, so each test's bytes were assembled by hand from the
"Message Formats" tables. Three of my hand counts of a length field were
wrong and the encoder right (recounted: StartupMessage 30, Parse 17, Bind
45); the tests now hold the recounted values. That is weaker evidence than
a capture from a real server, which stage 1 replaces it with.

Std has no byte string and no UTF-8 decoder today, so the samples use
`List Nat`, and names on the wire stay bytes. SW-7669 (the bytes type)
changes the representation, not the shape.

## 2. Injection is impossible by types

**The mechanism.** Three facts, each checked:

1. `Sql.execute` and `Sql.query` take a `Statement`, and a `Text` is not
   one: `[E-TYPE-MISMATCH] expected Statement, but this has type Text`
   **[run]**.
2. `Statement` is an `abstract type` (D3867). Outside its home, building
   one from its parts or updating one is `[E-ABSTRACT] Statement is
   abstract: it can't be built by hand outside Pg.Statement` **[run]**.
3. The home has no function that takes a value and gives SQL text. A value
   enters a statement only as a `Hole`, which the handler sends in Bind,
   after the statement's text was fixed by Parse. The documentation
   describes parameters as "supplying data values as separate parameters
   instead of having to insert them directly into a query string" **[web:
   protocol-flow]**; it does not say in so many words that a parameter is
   never parsed as SQL, which follows from Parse coming first.

The test "the statement's text is the same whatever the values are" stores
a parcel whose postcode is `'); drop table parcels; --`, reads it back
unchanged, and checks the two texts sent were the fixed ones **[run]**.

**The gap, and the feature that closes it.** Somebody has to write the SQL,
so one function takes SQL as text. In the sample it is
`Statement.template (fixed: List Text) (values: List Value)`, and nothing
stops `Statement.template ["… '${postcode}'"] []`: refused.sw's fourth
definition is accepted **[run]**. No library trick closes this: a function
can't ask whether its argument was a literal.

The compiler can. Today a numeral checked against `SafeNat` becomes the
record with that value (docs/syntax.md, "Numerals"). The same rule for
text:

> A text literal checked against a type `T` that has a `Text.Literal T`
> instance becomes `Text.Literal.build fixed holes`: `fixed` is the
> literal's text between its `${…}`s, and `holes` each `${e}` converted by
> the instance's `hole` function. `Text.Literal.build` can be called only
> by that rule; a program that names it gets an error.

`Sql.Statement`'s instance takes as a hole any type with a `Sql.Column`
instance, or another `Statement` (which is spliced in, keeping its own
values). A `Text` in a hole is therefore always a value. This is a fixed
rewriting to an interface, as numerals are, not a macro (D4169). Other
languages have the same device: Scala's `sql"…"` interpolators in doobie
and skunk, where "skunk never interpolates statement arguments" **[web:
typelevel.org/skunk/reference/Fragments.html]**; Haskell's
postgresql-simple gets a weaker form from a `Query` newtype that only a
literal converts to, there "to make it difficult to construct a SQL query
by concatenating string fragments" **[web:
hackage.haskell.org/package/postgresql-simple]**.

Every library surveyed that takes SQL text also has a named way round its
own wall: `Fragment.const` in doobie ("performs no escaping"), `#$` in
skunk ("a SQL injection risk"), `unsafe_fragment` in Ecto,
`uncheckedSql` in hasql-th, `UnsafeExpression` in Squeal **[web: §7's
sources]**. I recommend none for us. What they are used for has typed
answers:

| Need | Answer |
|---|---|
| An optional filter | `base ++ (if onlyMine then " and owner = ${user}" else "")`: both sides are statements; `Statement.append` renumbers nothing, since places are numbered when the text is made **[run]** |
| A column list | `${Sql.columns Parcel}`, from the type's declaration **[run]** |
| A sort order the caller chooses | an enumerated type and a `match` giving a literal for each |
| A list of values | one array parameter, `id = any(${ids})` (a later `Column` instance) |
| A table name from data | not offered. A multi-tenant schema name is the one real loss; if it is ever wanted, `Sql.Name.parse: Text → Option Sql.Name` accepting only `[a-z_][a-z0-9_]*`, printed in double quotes |

Migrations are the one place whole SQL texts come from files (§8).

## 3. The wire protocol we need

All from the current documentation, which is PostgreSQL 19's (released 19
November 2026) **[web: postgresql.org/docs/current/protocol-overview.html,
protocol-flow.html, protocol-message-formats.html]**.

**Versions.** Protocol 3.0 is spoken by 7.4 and later, 3.2 by 18 and
later; "libpq still uses protocol version 3.0 by default". The only change
in 3.2 that touches us is the cancel key growing from 4 bytes to a variable
length. *Use 3.0* (the startup packet's number 196608, 0x00030000), and
read BackendKeyData's key as "the rest of the message" so that 3.2 is a
one-line change.

**Framing.** Every message after the first is a type byte, then a four-byte
length that "includes itself, but not the message-type byte", then the
body. Numbers are big-endian; a String is bytes then a zero. The
StartupMessage has no type byte. `Frame.decodeEncode` is the theorem about
this layer **[run]**.

*A length has a limit, and an unknown type ends the connection.* wire.sw's
decoder answers `None` both for "wait for more" and for a length under 4, so
it would wait for ever on nonsense, and it reads the first bytes of an HTTP
answer as a message of over a gigabyte. The reader needs three answers: wait, a
message, or broken. The session probe refuses a type it doesn't know at once,
and a message over 64 KiB (64 MiB for a row) **[run, session]**. libpq does the
like, with 30,000 bytes for the types that are never long **[web:
fe-protocol3.c]**, and the documentation advises closing on an unknown type,
"since this probably indicates loss of message-boundary sync" **[web:
protocol-flow.html]**.

**Start-up and sign-in.**

| Step | Messages |
|---|---|
| (TLS, later) | SSLRequest (length 8, the number 80877103); the server answers one byte, `S` or `N`; on `S` the TLS handshake starts on the same connection. From 17 a client may instead start TLS at once, and then "is required to use the ALPN extension" with the name `postgresql` |
| Hello | StartupMessage: version, then name and value pairs (`user` is required; `database`), a zero |
| Sign-in | Authentication (`R`) with a code: 0 Ok, 3 cleartext password, 5 MD5, 10 SASL (a list of mechanisms), 11 SASL continue, 12 SASL final |
| Settings | ParameterStatus (`S`) several times, BackendKeyData (`K`: process id and the cancel key) |
| Ready | ReadyForQuery (`Z`) |

`password_encryption`'s "default is scram-sha-256", and has been since 14;
MD5 passwords are "deprecated and will be removed in a future release"
**[web: runtime-config-connection.html, auth-password.html]**. So a client
that only knows cleartext or trust can't sign in to a default installation
with a password: *SCRAM-SHA-256 is the first sign-in method, and MD5 is
never built.* Its exchange is AuthenticationSASL, SASLInitialResponse,
AuthenticationSASLContinue, SASLResponse, AuthenticationSASLFinal,
AuthenticationOk **[web: sasl-authentication.html]**. Channel binding
(`SCRAM-SHA-256-PLUS`) is optional: "a client is free to choose either
mechanism". The arithmetic inside (HMAC, the iterated hash, base64, the
nonce) is RFC 5802 and RFC 7677, which I did not read today **[guess]**;
what it needs from SW-7673 is §9.

**Simple against extended.** The simple protocol (`Q` with a String) "will
accept multiple SQL statements in the query string" and carries no
parameters: it is the extended one "using the unnamed prepared statement
and portal objects and no parameters". The extended protocol is Parse
(statement name, text, parameter types), Bind (portal, statement, formats,
each value as a length and bytes with -1 for null, result formats),
Describe, Execute (portal, row limit), Sync. "The query string contained in
a Parse message cannot include more than one SQL statement; else a syntax
error is reported."

*Recommend the extended protocol for every statement a program writes,*
with the unnamed statement and portal, parameter types left to the server
(type 0: "equivalent to leaving the type unspecified", inferred "in the
same way as it would do for untyped literal string constants"), all formats
text, and Parse, Bind, Describe, Execute and Sync sent in one write, which
the protocol allows ("sending a series of queries without waiting for
earlier ones to complete"). One round trip a statement. Named prepared
statements (skip the Parse the second time) are a later optimisation, not a
change of shape **[guess]**.

**Results.** ParseComplete (`1`), BindComplete (`2`), RowDescription (`T`:
for each column its name, table, type number and format) or NoData (`n`),
DataRow (`D`) for each row, CommandComplete (`C`: a tag such as `SELECT 3`
or `INSERT 0 1`), then ReadyForQuery (`Z`) with one byte: "`I` if idle …
`T` if in a transaction block; or `E` if in a failed transaction block".
That byte is the client's source of truth about transactions (§5). An empty
statement gives EmptyQueryResponse (`I`) in CommandComplete's place, which the
session probe had missed until the real server sent one **[real]**.

*Nothing is an answer until ReadyForQuery.* Outside a transaction block it is
Sync that commits, after CommandComplete, so a client that takes `INSERT 0 1`
to mean "saved" is wrong: with a constraint checked at the end, the server
answered `INSERT 0 1`, then error 23505, then `Z` **[real]**.

**Errors.** ErrorResponse (`E`) is a list of (code byte, String) ended by a
zero. `S` (severity), `C` (the five-character SQLSTATE) and `M` (message)
are always present; unknown codes are to be ignored **[web:
protocol-error-fields.html]**. After an error in the extended protocol the
server "reads and discards messages until a Sync is reached, then issues
ReadyForQuery", so one Sync per write means the client is never out of
step: it reads until `Z`, and whatever arrives between, the first error and
`Z`'s status are what the exchange ends with (proved over decoded messages:
`Talk.readyAgain` **[run, session]**). NoticeResponse (`N`) has the same layout and can
arrive at any time; it goes to `Log`.

`Sql.Error` keeps the SQLSTATE and the message, with the detail, hint, and
the table's, constraint's and column's names when sent. Programs branch on the
code (`23505`, a unique key taken), never on the message's words. What the
server names **[real]**:

| Code | Table (`t`) | Constraint (`n`) | Column (`c`) |
|---|---|---|---|
| 23505, a unique value taken | yes | `tools_name_key` | no |
| 23503, a reference missing | yes | `loans_tool_fkey` | no |
| 23514, a check broken | yes | `tools_check` | no |
| 23502, a null refused | yes | no | yes |

So a clash's column has to be found from its constraint (typed-database.md §2
B). The detail quotes the value (`Key (name)=(saw) already exists.`), and so
does the message of 22003 and 22P02: neither may go to the log.

**Cancelling.** "The frontend opens a new connection to the server and
sends a CancelRequest message" (the number 80877102, the process id, the
key); "the cancellation signal might or might not have any effect". Not in the
first version: with one connection no statement is dropped while it runs (§5),
and one that is too slow has its connection closed. A pool may want it.

**Not in the first version** **[guess]**: cancelling, COPY, LISTEN/NOTIFY, replication,
portals read a few rows at a time, the function-call message, GSS and
OAuth sign-in.

**Size.** About 25 message kinds are needed. The sample's 14 with their
tests and two proofs are 234 lines **[run]**; all 25 with a connection's
states (start-up, sign-in, one statement, recovery to `Z`) come to about
650 lines, and SCRAM about 120 more on top of SW-7673's hashes **[guess]**. The
session probe's come to about 510, scopes and reconnecting included, without
SCRAM **[run, session]**.

## 4. Values, types and rows

**Text, not binary.** The documentation's advice is the reason: "binary
representations for complex data types might change across server versions;
the text format is usually the more portable choice" **[web:
protocol-overview.html]**. Text is also what makes "numbers without
rounding" easy: every number arrives as its digits. Binary for `bytea` or
bulk numbers is a later optimisation behind the same `Column` interface.

Text output depends on session settings (a `timestamptz` is "displayed as
local time" in the session's zone, in a style that "follows DateStyle";
`bytea` "depends on the configuration parameter bytea_output") **[web:
datatype-datetime.html, datatype-binary.html]**. So the client pins them at
start-up, in the StartupMessage's pairs: `client_encoding=UTF8`,
`DateStyle=ISO`, `TimeZone=UTC`, `bytea_output=hex`, `IntervalStyle=iso_8601`
(the first three tried **[real]**). A pooler that resets sessions is a reason to check
ParameterStatus rather than assume.

**The types.** `Sql.Column a` says how an `a` is written as a parameter and
read from a column (the sample has `Text`, `Nat`, `Option`) **[run]**.

| Postgres (type number **[web: pg_type.dat]**) | Stitchwort | Notes |
|---|---|---|
| `int2` 21, `int4` 23, `int8` 20 | `Int`, `Nat`, and new types over them | Read from digits, exact. A `Nat` reading a negative is a row error. A number too big for the column is the server's error 22003, never a silent wrap **[real]**, which a request can cause: a key too big for the column is a
`None` from `find`, not a failure (typed-database.md §2 B). So the `row` mark must take a plain `Nat` or `Int`, and `ParcelId = new Nat`, which `@[json]` refuses because JSON's other end may round (D4176) |
| `numeric` 1700 | a `Decimal` (digits and a scale; std has `Rat` but no decimal type today) | Exact both ways. A `sum` over an `int8` column is one, whatever its value **[real]**. `NaN`, `Infinity`, `-Infinity` are legal values **[web: datatype-numeric.html]**: a row error, unless the column type says otherwise |
| `float8` 701 | nothing yet | `Float` is out of the first version (D4176), so there is no `Column Float`, and a `row` type with one is refused when the mark's instance is asked for |
| `bool` 16 | `Bool` | "always emits either t or f" **[web]** |
| `text` 25, `varchar` | `Text` | UTF-8, pinned |
| `timestamptz` 1184 | `Instant` | ISO form with the offset, `1997-12-17 07:37:16-08` **[web]**; with UTC pinned, always `+00`. **Microseconds:** see below |
| `timestamp` 1114, `date` | a local date-time, a date | Never an `Instant`: no zone was stored |
| `uuid` 2950 | `Uuid` (a new type over 128 bits) | "Output is always in the standard form" **[web: datatype-uuid.html]** |
| `json` 114, `jsonb` 3802 | `Json`, or `Sql.AsJson a` for a `@[json]` type | Through `Std.Json`'s parser (SW-7668), with json-numbers.md's rules. `json` gives back "an exact copy of the input text"; `jsonb` doesn't keep spacing or key order **[web: datatype-json.html]** |
| `bytea` 17 | `Bytes` | `\x` then hex |
| null | `Option a` | Only `Option` reads a null; a null in any other column is a row error naming the column **[run: the instance]** |

*A clock finer than milliseconds.* host-abilities.md §5.1 sketches `type
Instant = new Nat -- milliseconds since 1970`. Postgres keeps microseconds
**[guess: recalled]**, so a millisecond `Instant` rounds every timestamp it
reads, and a value written and read back is no longer equal to itself.
SW-7670 is building the clock now. *It should make `Instant` abstract with
named conversions (`Instant.fromUnixMillis`, `.unixMicros`), holding
microseconds or finer*, so the unit is not in any caller. This is the one
item here that touches work in flight.

**Rows become records.** deriving-from-shape.md already has the device: a
library declares its mark, `attribute row derives Sql.Record` and
`attribute row.name (name: Text) on field`, and the compiler builds the
instance from the type's description. `Sql.Record a` is

```
interface Record (a: Type) = { columns: List Text, read: Row → Result a Text }
```

and the sample writes two by hand as the mark would **[run]**. Three
choices, all mine and easy to change:

- *By name, not position.* The sample reads by position; the real one
  looks each field up in RowDescription's names, so `select *` and a
  reordered column list both work, and a missing column is an error naming
  it before any row is read.
- *A field `createdAt` is the column `created_at`* unless `@[row.name]`
  says otherwise. SQL names are case-folded unless quoted, so the camel
  case can't be the default.
- *A field's type needs a `Column`*, found by instance search, as
  `@[json]` needs a `Json.Codec`. A refined type (`Weight`, with its
  proof) gets its `Column` from its own `parse`: what the database holds
  is checked on the way in, so a row that breaks the invariant is an error
  at the edge, not a value with a false proof.

A row that doesn't fit is a `Fail` naming the column; it
is a bug or a schema that moved, not something a request can cause, which
is what §7's check is for.

## 5. The `Sql` ability, transactions, and one connection or many

```
ability Sql where
  execute: Statement → {Sql} Result (List Row) Error
  within: (Nat, Statement) → {Sql} Result (List Row) Error   -- `execute` from so many transactions deep; internal
  step: (Nat, Step) → {Sql} Result () Error           -- Begin, Commit, and Rest at a request's end; internal

def Sql.query [auto record: Record a] (statement: Statement): {Sql, Fail} List a

def Sql.transaction (work: () → {Sql, Fail | e} a): {Sql, Fail | e} a :=
  let _ := Sql.step (0, Begin)
  let result := Sql.marked work            -- each `execute` in `work` becomes `within (1, …)`, and each depth one more
  match Sql.step (0, Commit) with
    | Ok _ => result
    | Err error => Fail.fail error.message
```

**[run, session]**; Pg.sw has the earliest form, and the first probe's mark had
no depth ("A scope inside a scope", below, says why it needs one). (`execute` will also give the
command's row count; `Sql.one` and `Sql.optional` are `query` with the list
taken apart.)

*A database that fails is a `Fail`*, so a 500, and `execute` gives the error
as a value to a program that must tell errors apart. The `Fail`'s text goes to
the log and never into the answer, and keeps §9's rule: no value in it, so a
server's message that quotes one is left out. The earlier form performed `Throw Error`, which doesn't hold: a function's row takes one
`Throw` (`E-DUPLICATE`), so no function could both use the database and
throw a refusal of its own **[run, probe]**.

**What a handler offers.**

| Handler | What it does |
|---|---|
| `Sql.postgres connection` | One connection, into `Net`. What stage 2 ends with |
| `Sql.pooled pool` | Takes a connection for each statement outside a transaction and for each whole transaction. Built with the concurrency model |
| `Sql.fake answer` | §6 |
| `Sql.logged` | Passes each statement on and writes its text and time to `Log`. The text is safe to log *because* values are never in it; values are not logged |

**A transaction is a scope** (request-pipeline.md §6.2: "commit on return;
anything else never commits"). It catches nothing: work that throws, fails
or is dropped simply never reaches Commit. `Sql.transaction work`:

| How `work` ends | What happens | Checked |
|---|---|---|
| Returns | Commit; a commit the server refuses is a `Fail`. *No error isn't enough:* in a failed block the server answers `COMMIT` with the tag `ROLLBACK` and no error **[real]**, so the client looks at the block's status before and the tag after. *Any* return: a refusal returned as `Err` saves what was written before it, so a refusal is thrown | test "a transaction that returns is committed" **[run]**; the returned refusal **[run, probe]** |
| Throws, or fails | It goes on outwards; the handler rolls back, below | tests "a refusal thrown from a transaction takes back what came before it", "a failure of another kind…" **[run, probe]** |
| A statement fails and the error is swallowed | The server refuses everything until the block ends ("queries will be rejected until block is ended" **[web]**); a Commit then rolls back, and the scope fails rather than return as if it had committed. A table's insert, whose clash is meant to be handled, therefore has a savepoint round it (typed-database.md §2 B) | tests "a clash the program handled…", without a savepoint and with one (which the fake takes on trust) **[run, probe]** |
| Dropped: an outer handler never resumes (a time limit) | Neither Commit nor Rollback runs; no code of the scope's runs at all | test "work dropped mid-transaction…" **[run]** |

Dropped work is what effect handlers make easy to get wrong: there is no
`finally`. The design doesn't need one, because the handler's state lives
outside the dropped work, the scope's statements are marked, and the server
tells the truth:

1. The handler hears each exchange out, to `Z` or to its own time limit,
   before the program goes on; at the limit it closes the connection. So
   no answer is ever owed on a connection that is kept. (This paper first had
   the handler record that it was owed one, for work dropped mid-statement.
   With one connection that can't be seen: whatever drops the handler while it
   waits drops its record too **[guess: reasoned in the session probe, not
   run]**. A pool whose record outlives a request needs the rule back.)
2. Before a connection is used for anything else (a statement that isn't
   marked, the next `Begin`, the end of the request, its return to the pool),
   the handler looks: a scope still open means its work was dropped, so it
   sends Rollback. An unmarked statement
   is why the mark is needed: looking only at `Begin` and the pool, as this
   paper first had it, let the next plain statement on a single connection
   run inside the abandoned transaction, answer `Ok` and never be saved
   **[run, probe]**.
3. A connection lost inside a transaction stays lost until the transaction
   ends: every later statement of it is refused, and so is its Commit. A
   program can swallow the first error, and a handler that then reconnected
   would run the rest outside any transaction, each statement saved by itself
   **[run, session]**; with the server stopped mid-transaction, nothing of it
   was kept **[real]**.
4. If the connection is closed instead, the server does it: "for either
   normal or abnormal termination, any open transaction is rolled back,
   not committed" **[web: protocol-flow.html]**.

The cost is that a refused transaction keeps its locks until one of those
moments, so the runner ends every request by looking.

The same page warns that a statement *outside* a transaction block that is
in flight at disconnect may still commit. So a dropped request is safe
exactly when its writes were inside `Sql.transaction`, which is why the
framework's runner puts one round each request.

*Reconnecting.* A server that restarts leaves a dead connection behind, and
the question is whether to send the statement again:

| The connection is found dead | Send again? |
|---|---|
| before anything is sent on it | yes |
| after sending a read of the table functions | yes |
| after sending a transaction's first statements | yes: without its `COMMIT` nothing of it can have been saved |
| after sending a later statement of a transaction | no: what came before it is gone, so the transaction fails |
| after sending a write outside a transaction, or the program's own SQL | no: it may have been saved |
| after sending `COMMIT` | no: it may have been saved |

The last two are a `Fail` that says nobody knows (code 08007, the standard's
`transaction_resolution_unknown`), since the same silence came with the rows
saved and with them lost **[run, session]**. To make the first row the usual
one, the handler looks before it sends: outside a transaction, a `receive`
that doesn't wait finds a connection the server has closed. Without the look a
plain insert after a restart is a needless failure **[run, session]**.

*Begin is lazy:* `Sql.step Begin` only notes that a transaction is wanted,
and `BEGIN` travels in the same write as the first statement, so a request
answered 401 or 404 opens nothing (request-pipeline.md's guess, and no
extra round trip). `BEGIN` and a statement before one Sync are two statements
in a block, `Z` saying `T` **[real]**.

*A scope inside a scope* is a savepoint. The mark carries the depth because an
inner `Begin` is otherwise the same operation as a new transaction's after a
dropped one, and joining the outer scope, as this paper first had it, would
save half of what a dropped inner one wrote. A statement that arrives from less
deep than the scopes open means the deeper ones were dropped, so the handler
sends `ROLLBACK TO` first, and the outer scope goes on **[real]**. `SAVEPOINT`
and `RELEASE` travel in the write of the statement after them, so a scope costs
no round trip unless it is taken back: lending a tool, three statements in two
scopes with a savepoint round the insert, is four writes with its `COMMIT`
**[real]**. Retry
on a serialisation failure re-runs `work`, which is only right if its other
effects can be repeated: not in the first version, and then in the library,
which sees the code.

**One connection or a pool, with no concurrency model chosen.** The
ability's operations name no connection, and a program can't hold one. So:

| Model (concurrency.md, undecided) | Connections | Code needed |
|---|---|---|
| One request at a time | one, opened by the runner | `Sql.postgres` |
| Shared-nothing workers | one a worker; the workers *are* the pool | the same |
| Many requests in one runtime (parking) | a pool: idle connections and waiting requests | `Sql.pooled`, which needs that runtime's way to wait; about 150 lines **[guess]** |

The contract a program may rely on is the same in all three: statements
inside one `Sql.transaction` go to one connection in order; outside one,
each may go anywhere. A program must therefore not rely on session state
(`SET`, temporary tables, session locks) outside a transaction. Nothing
here has to be decided before concurrency is.

## 6. The fake

Three levels, and the recommendation is to use the first most:

1. **Fake the application's own ability.** layered.sw's `parcelsInMemory`
   fakes `Parcels`, and every service and controller test runs on it. No
   SQL is involved, which is right: those tests aren't about SQL.
2. **`Sql.fake answer`**, for testing `Parcels.inSql` itself and the
   transaction scope. `answer` is the test's own function from a
   statement's text and values to rows, over a table type of the test's
   choosing (Parcels.sw's is under 20 lines) **[run]**. The fake supplies the
   protocol's behaviour around it: values apart from text, a transaction's
   private copy, a failed transaction refusing everything, a commit of a
   failed one rolling back, dropped work discarded at the next statement outside it. It
   understands no SQL, so it can't tell a wrong statement from a right one.
3. **A real Postgres**, in a command run outside `test` (tests are pure):
   the conformance run of stage 1 and §7's check. This is where a
   statement's SQL is tested.

Not recommended: an in-memory SQL engine in Stitchwort. It is a database's
front half (thousands of lines), and wherever it differed from Postgres
the tests would be wrong in the dangerous direction.

One level down, a fake `Net` tests the client itself (host-abilities.md §5.1).
A recorded conversation can be played back, and the session probe does so with
the real server's bytes. But `Net.scripted`'s peers speak without waiting to be
asked, so the look at an idle connection (§5) takes the next answer for news,
unless the script puts a wait before each **[run, session]**. For errors and
lost connections a peer that answers what it hears is worth more.

## 7. Checking statements against the schema

What others do **[web: each project's own documentation, URLs below]**:

| Library | The user writes | Checked | When | What it costs |
|---|---|---|---|---|
| postgresql-simple (Haskell) | SQL text, `?` places | nothing | run time | nothing |
| hasql-th (Haskell) | a quasi-quote with every type written in it | syntax; types are declared, not compared with a schema | compile time | every parameter and column annotated |
| postgresql-typed (Haskell) | a quasi-quote | syntax, names, parameter and result types | compile time, against a live database | a database, with the right schema, at every build |
| PGOCaml (OCaml) | `[%pgsql …]` | the same, with nullability from the catalogue | compile time, live database | the same |
| ppx_rapper over caqti (OCaml) | SQL with typed holes | syntax only | preprocessing | types by hand |
| Squeal, Rel8, Opaleye (Haskell) | a typed embedding, the schema as Haskell types | everything, against those types; the types against the database: not checked | compile time | "a lot of type level magic" (Rel8's README); no SQL text |
| FSharp.Data.SqlClient, SQLProvider (F#) | SQL text, or queries over provided types | parameter and result types | compile time, live database or a saved schema file | a database or the file |
| doobie (Scala) | `sql"…"` | arity, types, nullability ("a weak guarantee") | in tests, against a live database | the tests must exist |
| sqlx (Rust) | `query!("…")` | parameter and column types, nullability inferred | compile time, live database or a saved `.sqlx` directory | the database, or keeping the directory fresh; dynamic statements "cannot be used with the macros" |
| squirrel (Gleam), sqlc (Go), PgTyped (TypeScript) | `.sql` files | parameter and column types | a code-generation step, live database (sqlc also has an analyser of its own) | the step; one file a statement |

Most of the ones that check SQL text use the same mechanism: Parse, then
Describe, and read the server's ParameterDescription and RowDescription
without running anything (postgresql-typed, PGOCaml, squirrel, sqlx; sqlc's
`db-prepare` rule). Its known limits: the answer doesn't say whether a
result column can be null ("we can't know if a column is nullable just from
the server's previous answer", squirrel's source), so they add a catalogue
lookup and guess at expressions; "if a NOT NULL column is brought in by a
LEFT JOIN then that column may be NULL" (sqlx), which sqlx and squirrel
patch by reading `EXPLAIN` output whose format is "not stable or completely
documented"; and "Postgres doesn't expose any data about the nullability of
query parameters" (squirrel).

**Recommendation: a command, a snapshot, and no database at build time.**

- `stitchwort sql check` connects to a development database. For every
  statement literal in the project it sends Parse and Describe, and
  compares: each hole's `Column` type with the parameter's type, and the
  `Record` asked for at the call (`Sql.query`'s `a`) with the columns'
  names and types, taking nullability from the catalogue where the column
  is a plain table column and otherwise requiring an `Option`.
- It writes what it learned to a file kept in the repository, keyed by
  each statement's text. `stitchwort check` only compares: a statement
  whose text has no entry, or whose record no longer matches its entry, is
  a warning that says to run the command. Builds stay hermetic.
- Statements joined at run time (`++`) are checked piece by piece where a
  piece parses alone, and otherwise not at all; the command lists those.

This is sqlx's saved-directory mode without its macro, and it is possible
only because statements are literals the compiler can list (§2): the
choice that makes injection a type error is the same one that makes the
check possible. It needs nothing from the first three stages beyond that,
so it can be decided late. Without it the first version is where hasql and
skunk are: types by hand, mistakes found by the conformance run.

## 8. Migrations, briefly

Numbered `.sql` files in a folder, applied in order, each in a transaction
with a row added to a `schema_migrations` table (number, name, a hash of
the file); a session lock so two starting services don't both apply; a file
whose hash changed after it was applied is an error **[guess: the common
shape, not surveyed]**. Run by a command, or by the service at start-up
before it listens.

A migration is the one place a whole SQL text comes from a file and holds
several statements, so it is the one use of the simple protocol (which
accepts several **[web]**). It has its own type, `Sql.Script`, made only by
`Sql.migrations folder` through `Files`, and run only by `Sql.migrate`: no
value from a request can reach either. Migration files are code and are
trusted as code.

§7's snapshot is then "the schema after every migration", which the
command can build in an empty database by itself.

## 9. What must be right before this is built

**From the network layer** (host-abilities.md stage 3). Its sketch has
`connect`, `send`, `receive`, `listen`, `accept`. The client needs exactly:

| # | Operation | Why | In the sketch? |
|---|---|---|---|
| 1 | `connect (host, port)` by name, giving up after a time limit | the database is down | yes, without the limit |
| 2 | `send (socket, bytes)` sends all of it or fails | no partial writes to handle | yes |
| 3 | `receive socket` gives at least one byte, whatever has arrived, or says the other end closed | messages cross reads; the decoder keeps the remainder **[run: "a message cut short…"]** | yes |
| 4 | **a time limit on `receive`** (or the concurrency layer's cancelling of a wait) | a silent server would hold a worker for ever | **no** |
| 5 | **`close socket`**, at once | Terminate then close; a pool discards a broken connection; "closed, so rolled back" (§5) must not wait for a collector | **no** (only release on the last reference) |
| 6 | **`secure (socket, serverName)`: start TLS on a connection already open**, the host checking the certificate | Postgres starts in the clear and upgrades after SSLRequest **[web]**. "Connect with TLS" alone only fits servers from 17, and then the host must let the ALPN name be set | **no** |
| 7 | a second connection while the first waits | CancelRequest **[web]**, so not in the first version | yes |

And a `receive` with a limit of zero that doesn't wait, for the look at an idle
connection (§5): `Net` has it. For tests, a scripted peer that is a function of
what it has heard (§6).

Not needed: UDP, waiting on several sockets at once, Unix-domain sockets
(local Postgres also listens on TCP). A server may accept connections
without TLS (`ssl`'s "default is off"; `host` lines "match SSL or non-SSL
connection attempts" **[web: auth-pg-hba-conf.html]**), so item 6 can come
after the first working client; hosted databases generally insist on it
**[guess]**.

**From the bytes type** (SW-7669): a slice without copying, joining many
pieces without quadratic cost, big-endian numbers of 2 and 4 bytes both
ways, UTF-8 both ways with a failure as a value, and `List Nat` views so
`Frame.decodeEncode` can be restated over `Bytes`.

**From SW-7673** (cryptography and sign-in), for SCRAM-SHA-256
**[guess: from RFC 5802 as I remember it; that paper should confirm]**:

- SHA-256 and HMAC-SHA-256 over `Bytes`.
- The iterated hash (PBKDF2 with HMAC-SHA-256) at a count *the server
  chooses* (`scram_iterations`: "the default is 4096" **[web]**). That is
  about 8,000 hash blocks a connection: fine natively, possibly tens of
  milliseconds written in Stitchwort. If SW-7673 writes SHA-256 in
  Stitchwort, this is the case to measure.
- Random bytes from the host (the nonce), and base64 both ways.
- Password preparation (SASLprep): the first version accepts printable
  ASCII passwords and refuses others, rather than carry Unicode tables.
- From TLS, if channel binding is ever wanted, the connection's binding
  data. Not in the first version.
- Not needed: MD5, comparing secrets in constant time (the client checks
  the server's signature, which isn't secret), anything about tokens.
- A rule worth stating there: the database password comes from `Env` or a
  secrets ability, and no `Sql.Error` or log line carries a value.

**From the marks** (deriving-from-shape.md stage 2): that a library outside
the compiler can declare `attribute row derives Sql.Record` with a field
attribute, and that a derived instance can ask for another interface
(`Column`) per field. Both are already its design.

**From the clock** (SW-7670): `Instant` abstract and finer than a
millisecond (§4).

**From the language:** question 1.

## 10. Stages

Lane-hours, **[guess]**, scaled to how lanes have run. Each needs the ones
above it; 1 to 3 are host-abilities.md's stage 5 (10 to 15 there, 10 to 16
here).

| # | Stage | Ends in | Size | Stop if |
|---|---|---|---|---|
| 1 | **The wire and one connection.** All the messages over `Bytes`, with `Frame.decodeEncode` restated; start-up with trust and cleartext sign-in; one statement by the extended protocol; errors, recovery to ReadyForQuery and reconnecting (§5). Tests on a scripted `Net`, and a conformance command against a real Postgres (from Nix) that replaces §1's hand-built bytes with captured ones | a program that runs `select 1` against Postgres | 4 to 6 | the protocol code passes 1,000 lines without SCRAM: weigh a bound driver (host-abilities.md's rule was 1,500 with everything) |
| 2 | **`Sql`.** `Statement` (with `template` public until question 1's feature lands), `Column` for the types of §4 that exist, `Record` by hand, `Sql.postgres`, `Sql.transaction` with the dropped-work rule, `Sql.fake`, `Sql.logged`; `Parcels.inSql` | layered.sw's `curl`, with the parcels in Postgres | 3 to 5 | a statement costs over a millisecond of our own time against a local server: profile before going on |
| 3 | **SCRAM-SHA-256**, on SW-7673's primitives; then TLS through `Net.secure` | sign-in to a default installation; then to a hosted one | 3 to 5 | the iterated hash takes over 100 ms: ask the host for it |
| 4 | **The `row` mark and literal statements** (the compiler side: question 1, and deriving-from-shape.md stage 2's library marks) | §0's program as written | 4 to 6 | the literal rule needs more than the numeral rule's shape: back to a note |
| 5 | **A pool, time limits and cancelling** | after the concurrency decision | 3 to 5 | |
| 6 | **Migrations and `stitchwort sql check`** (question 3) | a statement with a misspelt column is a warning in `check` | 6 to 9 | nullability needs `EXPLAIN` parsing to be useful: ship without outer-join inference, as PGOCaml does |

23 to 36 in all. In lines **[guess]**: protocol and connection 650, SCRAM
120, values and columns 300, statements, records and the ability 250, the
fake 100, the pool 150, migrations 130: about 1,700.

## 11. Questions that are Matt's

A fourth, whether a failed database is a `Fail` (§5 assumes yes), is
typed-database.md §8's second.

1. **Statements as literals with holes?** *Recommend yes.* The problem:
   SQL has to be written somewhere, and today the only way to take it is a
   function from `Text`, through which a careless line can pass a
   request's data (`refused.sw`'s last definition, accepted **[run]**).
   The change: a text literal where a `Sql.Statement` is expected becomes
   a statement, each `${…}` a parameter (§2's rule, general: any type with
   a `Text.Literal` instance). What it does: `Sql.query "select … where id
   = ${id}"` is the only way to write SQL, so injection is a type error,
   and every statement is listed for §7's check. Example of what is then
   refused: `let text := "… '${postcode}'"` followed by `Sql.query text`.
   Cost: 4 to 6 lane-hours in the elaborator **[guess]**, one new
   user-visible rule, no new syntax. If no: `Statement.template` stays
   public, and injection is prevented by care at one well-known name.
2. **Is TLS part of the first database stage?** *Recommend no:* stages 1
   to 3 reach a local or sidecar Postgres with SCRAM over a plain
   connection, and TLS follows when `Net.secure` exists. The other answer
   puts `Net.secure` and SW-7673's TLS decisions in front of the first
   stored parcel. Example: with "no", `localhost:5432` and a database
   behind a proxy work first; a hosted database that insists on TLS waits
   for stage 3's second half.
3. **Build the schema check (stage 6)?** *Recommend yes, last.* Example:
   `select ownr from parcels` is today a failure at run time, on the first
   request that reaches it; with the check it is a warning in `stitchwort
   check` once the snapshot is refreshed. It costs 6 to 9 lane-hours and a
   file to keep fresh, and needs question 1's "yes".

## 12. Findings

- **An abstract type breaks the generated definitions of every later type
  in its namespace.** Five lines: `namespace Repro`, `abstract type Sealed
  = { n: Nat }`, `type Step = | Begin | Commit` give `[E-INTERNAL]
  internal error: deriving == for Repro.Step failed … this is a bug in the
  compiler` **[run]**; an `ability` declared there fails with
  `E-TYPE-MISMATCH` on its own declaration. Presumably the home's sealing
  (every `def` opaque) reaches the compiler's own generated definitions.
  The sample works round it with a namespace for the abstract type alone.
- **A handler can't have one clause for each constructor of an operation's
  argument** (`| Sql.step Begin, resume` and `| Sql.step Rollback, resume`
  are `E-DUPLICATE: two clauses for step`) **[run]**. A `match` inside one
  clause does it; the message could say so.
- **`Instant` in milliseconds would round every database timestamp** (§4),
  and SW-7670 is building it now.
- The fold is `List.foldLeft`; `foldl` got a good "did you mean". No
  friction worth a ticket.

## 13. What I couldn't verify

- wire.sw's own bytes haven't met a real server. The session probe's have,
  PostgreSQL 18.7, with trust sign-in on this machine: no password, no TLS, no
  second connection at once, so no lock was ever waited for.
- SCRAM's arithmetic and SASLprep (RFC 5802, RFC 7677, RFC 4013) were not
  read today; §9's list is from memory.
- That Postgres stores microseconds, and the code 40001: recalled here, read
  since (typed-database.md §9). The rest that this list had as recalled is now
  seen **[real]**: the StartupMessage takes run-time settings (`TimeZone` and
  `DateStyle` came back as asked), the codes 23505, 22003 and 25P02, and int8
  as plain decimal digits.
- The quotations came through a summarising fetch. The Postgres ones were
  reported as verbatim from the downloaded pages; the libraries' ones
  should be spot-checked before anything public cites them. Two sources
  are code, not documentation (PGOCaml's ppx, squirrel's `postgres.gleam`).
- Every size and the line counts beyond the samples' 591.
- Speed: nothing was measured. Text values through `List Nat` would be
  slow; the estimate assumes SW-7669's bytes.

## Sources

PostgreSQL 19 documentation, `https://www.postgresql.org/docs/current/`:
`protocol-overview.html`, `protocol-flow.html`,
`protocol-message-formats.html`, `protocol-error-fields.html`,
`sasl-authentication.html`, `auth-password.html`, `auth-pg-hba-conf.html`,
`runtime-config-connection.html`, `datatype-numeric.html`,
`datatype-boolean.html`, `datatype-datetime.html`, `datatype-uuid.html`,
`datatype-binary.html`, `datatype-json.html`; release notes
`https://www.postgresql.org/docs/release/14.0/`, `/17.0/`, `/18.0/`; type
numbers from
`https://raw.githubusercontent.com/postgres/postgres/master/src/include/catalog/pg_type.dat`.

Libraries:
`https://hackage.haskell.org/package/postgresql-simple/docs/Database-PostgreSQL-Simple.html`;
`https://github.com/nikita-volkov/hasql-th`;
`https://hackage.haskell.org/package/postgresql-typed`;
`https://github.com/morphismtech/squeal`;
`https://github.com/circuithub/rel8`;
`https://github.com/tomjaguarpaw/haskell-opaleye`;
`https://github.com/darioteixeira/pgocaml` and
`https://sources.debian.org/src/pgocaml/4.4.0-1/ppx/ppx_pgsql.ml`;
`https://github.com/roddyyaga/ppx_rapper`;
`https://fsprojects.github.io/FSharp.Data.SqlClient/`;
`https://fsprojects.github.io/SQLProvider/`;
`https://typelevel.org/doobie/docs/06-Checking.html` and
`08-Fragments.html`; `https://typelevel.org/skunk/reference/Fragments.html`;
`https://docs.rs/sqlx/latest/sqlx/macro.query.html` and
`https://github.com/launchbadge/sqlx/blob/main/FAQ.md`;
`https://github.com/giacomocavalieri/squirrel` (README and
`src/squirrel/internal/database/postgres.gleam`);
`https://docs.sqlc.dev/en/latest/howto/vet.html`;
`https://pgtyped.dev/docs/`; `https://ecto.hexdocs.pm/Ecto.Query.html`.
