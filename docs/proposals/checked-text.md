# Checked text: a literal that is a statement, an address or a date

**Status:** proposal, 23 Dec 2026 (SW-7684). Nothing here is built. The
"today" programs are in [checked-text/today/](checked-text/today/) and were
checked and tested with tonight's compiler; the "with the feature" programs
are [checked-text/with-the-feature.sw.txt](checked-text/with-the-feature.sw.txt)
and were not run.

Claims are marked **[run]** (I ran it tonight), **[web]** (read on the page
cited, by a research agent, tonight), **[guess]** (neither).

## 0. The page that stands alone

**The problem.** Some values are most naturally written as text in the
source: a SQL statement, an address with holes, a date. Two papers of
tonight want this: postgres.md, so that a request's data can never become
part of a statement's text, and routing.md's candidate C, where a handler's
type is computed from `"/parcels/{id:Nat}"`. Today a library can get most of
the way with an ordinary function and a proof the compiler computes, and I
ran that. What it can't do is three things: put a value where it belongs in
the text (`${id}`), say *where* in the text the mistake is, and guarantee
that a statement's text was typed into the source.

**Before and after.**

| | Today **[run]** | With the feature **[not run]** |
|---|---|---|
| A statement | `Statement.of "select … where id = ? and owner = ?" [param id.value, param owner]` | `"select … where id = ${id.value} and owner = ${owner}"` |
| A request's text spliced in | refused, by `E-AUTO-STUCK`: "can't decide `Today.SqlText.fine ("select … '" ++ postcode ++ "'")` here", with a note printing the check's insides | `E-TYPE-MISMATCH`: "expected `Statement`, but this has type `Text`", with a note saying a statement is written as a literal |
| The same, on purpose | **accepted**: ask the library's check at run time (`if ok: fine sql = True then Statement.of sql []`), and `x' or 'a' = 'a` goes through ([Gap.sw](checked-text/today/src/Today/Gap.sw)) | impossible: nothing a program can name builds a `Statement` from a `Text` |
| A value short | "`Today.SqlText.places "select …" = [param id].length` is false, so `Today.Sql.Statement.of` can't be called" | can't happen: each value is in its place |
| A quote left open | "`Today.SqlText.fine "select … 'ada"` is false", under the whole call | "this isn't a `Statement`: this quote is never closed", under the quote |
| A date | `Date.of "2026-12-25"` | `"2026-12-25"` where a `Date` is expected |
| Month 13 | "`Today.DateText.problem "2026-13-01" = None` is false", under the whole call | "this isn't a `Date`: the month is 01 to 12", under the `13` |
| An address | `Route.on Get "/parcels/{id:Nat}" (id => …)`: works, the handler's type computed from the text | the same line; only the messages change |
| `{id:nat}` for `{id:Nat}` | "this is a function, but the expected type is `Nat`" (the type error comes before the proof) | "this isn't an `Address`: a hole's kind is Nat or Text", under `nat` |

**The change.** One rule, the one numerals already follow (`(10: SafeNat)`,
`(3: Fin 5)`): *a text literal checked against a type that has a
`Text.Literal` instance is that type's value.* The compiler runs the
instance's `read` on the literal's fixed text. If `read` answers a mistake,
that is the error, at the characters it names. If not, the literal is an
ordinary call with the fixed text, the holes' values and a proof that `read`
succeeded: nothing new for the kernel. Each `${…}` is converted by an
instance the type chooses, so in a statement it is a parameter, never text.
A literal checked against `Text`, or against nothing known, is exactly what
it is now. No macro (D4169), no new syntax, no change to either formatter
**[guess: they don't look inside a literal's type]**.

**What it should do.** Injection becomes a type error with no way round it
(every library surveyed in §2 that offers this also ships a way round it;
we wouldn't). The likeliest mistakes get one-line messages under the wrong
characters. The cost of checking is small: 50 statements of 690 characters
each, checked by three scans of the text, added about 2 s to a check, so
about 40 ms each **[run, one pair of runs]**.

**A small start.** Stage 0 is not this feature. It is two fixes to `auto`
found while writing the "today" column, about 2 to 3 lane-hours
**[guess]**, and it gives dates and addresses most of the "after" column:
library-written messages, though under the whole call, not the character.
The feature proper is stages 1 and 2, about 6 to 8 lane-hours **[guess]**,
and is worth building only when the SQL library is (postgres.md stage 4),
since holes and the no-way-round guarantee are what stage 0 can't give.

**Questions for Matt** (§8): build it, and when; whether the expected type
alone picks the literal's meaning, or a prefix; whether the mechanism has
any unchecked way in.

## 1. What runs today

[checked-text/today/](checked-text/today/): `src` is three small libraries
and their uses; `mistakes` is 14 programs meant to be refused, with the
compiler's output in [messages.txt](checked-text/today/mistakes/messages.txt).
6 tests pass **[run]**.

The device is the one routing.md's candidate C used: a function takes the
`Text` and an `[auto]` argument whose proposition the compiler decides by
computing on that text.

```
def Statement.of (sql: Text) (values: List Value)
    [auto fine: fine sql = True]
    [auto filled: places sql = values.length]:
    Statement

def Date.of (text: Text) [auto fine: problem text = None]: Date

def Link.to (address: Text) [auto fine: problem address = None]: Takes (pieces address) Text
```

Five things it showed.

1. **It already refuses a spliced text, by accident.** The check can't be
   computed on a text with a variable in it, so `Statement.of "… '${postcode}'"
   []` and the same through a `let` are both `E-AUTO-STUCK` **[run]**. This
   is better than postgres.md §2 assumed ("no library trick closes this").
   It stops the careless line. It doesn't stop a determined one: a program
   can ask the same check at run time and pass the proof
   ([Gap.sw](checked-text/today/src/Today/Gap.sw), accepted, and its test
   shows `x' or 'a' = 'a` reaching the statement's text **[run]**). No check
   on the text's shape can tell an injected condition from a written one.
2. **Values sit apart from their places.** `?` in the text and a list
   after it. A value short is caught (the second `auto`), with a message
   that shows the machinery. A value in the wrong order isn't caught when
   the types agree.
3. **The message is the proposition, not the reason.** `Date.problem`
   computes `Some "the month is 01 to 12"`, and the message says
   "`problem "2026-13-01" = None` is false". The reason was computed and
   not shown. And it points at the whole call.
4. **A type error wins over the proof.** `{id:nat}` makes the handler's
   computed type wrong, and that is reported instead of the library's "a
   hole's kind is Nat or Text" (routing.md found the same).
5. **The check can't live in the type's home.** An abstract type's home
   seals its functions, and an `[auto]` argument then can't compute them
   even on a literal: `Date.of "2026-12-23"` was `E-AUTO-STUCK` until
   `problem` moved to a namespace outside the home (`Today.DateText`,
   `Today.SqlText`) **[run]**. `byComputing` does prove the same closed
   equation outside the home **[run]**, as docs/syntax.md says it should,
   so this is `auto` lagging behind, and the note under the error ("they
   compute only on values with no variables in them", about a value with
   none) is wrong. §9, finding 1.

So without a language feature the best answer costs: `?` and a list for
SQL, with one deliberate way round; messages that name a proposition; the
check kept outside the home. For dates and addresses that is nearly good
enough, and stage 0 makes it good enough. For SQL and HTML it isn't,
because the point there is a guarantee.

## 2. What other languages do

Each row is from the page cited **[web]**. "Not verified" items are in §10.

| System | What you write | Picked by | Checked when | A hole is | Way round |
|---|---|---|---|---|---|
| Scala, doobie | `sql"… where code = $code"` | prefix | hole types at compile time (`Put`); the SQL only by a `.check` against a database, in tests | a `?` parameter | `Fragment.const`: "performs no escaping … an injection risk" |
| Scala, skunk | `sql"… WHERE code = $varchar"` | prefix | hole types | an encoder, becoming `$1` | `#$`: "a SQL injection risk" |
| Haskell `OverloadedStrings` | `"select …" :: Query` | expected type | not at all: `fromString` is an ordinary function, run at run time | none | all of it is raw text |
| Haskell quasiquotes, hasql-th | `[singletonStatement\| select … $1 :: int4 \|]` | macro | SQL syntax at compile time; types written in the SQL | `$1`, typed | `uncheckedSql` |
| F# `printf`, `$"%d{x}"` | `printfn "%s is %d" name age` | a compiler rule for literals at a format type | compile time | formatted text | n/a |
| F# type provider | `SqlCommandProvider<"SELECT …", conn>` | macro-like | compile time, against a live SQL Server | `@name`, typed | none documented |
| JS tagged templates, postgres.js | `` sql`… where id = ${id}` `` | prefix | run time | `$1`, sent apart | `sql.unsafe` |
| Swift, GRDB | `execute(literal: "… WHERE id = \(id)")` | expected type | hole types, by overloads of `appendInterpolation` | a `?` argument | the `sql:` label takes a plain `String` |
| Rust `format!`, sqlx `query!` | `query!("… WHERE name = $1", name)` | macro | compile time; sqlx against a live database or a committed `.sqlx` folder | a bind argument only; no text holes | `query(AssertSqlSafe(…))` |
| Lean 4 `s!` | `s!"1 + 1 = {1 + 1}"` | prefix macro | types only | spliced text (`toString`) | n/a |
| Idris 2 | `"abc"` at `ty` is `fromString "abc"` | expected type | compile time if `fromString` takes an auto proof (shown in its docs for numbers) | interpolation is always `String` | n/a |
| OCaml formats | `Printf.printf "%d items" n` | expected type (`format6`) | compile time | formatted text | `Scanf.format_from_string`, at run time |
| C#, EF Core | `FromSql($"… {user}")` | expected type (`FormattableString` or `string`) | no | a `DbParameter` | `FromSqlRaw` |
| Unison | text only | | | | |
| Elm | `Regex.fromString "[a-z]+"`, a `Maybe` at run time; or combinators (`s "blog" </> int`) | a function call | run time | | |

Sources: Scala
<https://docs.scala-lang.org/scala3/book/string-interpolation.html>; doobie
<https://typelevel.org/doobie/docs/08-Fragments.html>,
<https://typelevel.org/doobie/docs/06-Checking.html>; skunk
<https://typelevel.org/skunk/reference/Fragments.html>; GHC
<https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/overloaded_strings.html>;
postgresql-simple
<https://hackage.haskell.org/package/postgresql-simple/docs/Database-PostgreSQL-Simple.html>;
hasql-th
<https://hackage-content.haskell.org/package/hasql-th-0.5.1.3/docs/Hasql-TH.html>;
F#
<https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/plaintext-formatting>,
<https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/interpolated-strings>,
<https://fsprojects.github.io/FSharp.Data.SqlClient/>; JavaScript
<https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Template_literals>,
<https://raw.githubusercontent.com/porsager/postgres/master/README.md>;
Swift
<https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0228-fix-expressiblebystringinterpolation.md>,
<https://raw.githubusercontent.com/groue/GRDB.swift/master/Documentation/SQLInterpolation.md>;
Rust <https://doc.rust-lang.org/std/fmt/index.html>,
<https://docs.rs/sqlx/latest/sqlx/macro.query.html>,
<https://docs.rs/sqlx/latest/sqlx/fn.query.html>; Lean
<https://lean-lang.org/doc/reference/latest/Basic-Types/Strings/>; Idris
<https://idris2.readthedocs.io/en/latest/reference/overloadedlit.html>,
<https://idris2.readthedocs.io/en/latest/reference/strings.html>; OCaml
<https://ocaml.org/manual/5.3/api/Stdlib.html>; C#
<https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/tokens/interpolated>,
<https://learn.microsoft.com/en-us/ef/core/querying/sql-queries>,
<https://github.com/dotnet/efcore/issues/10996>; Unison
<https://www.unison-lang.org/docs/language-reference/literals/>; Elm
<https://raw.githubusercontent.com/elm/regex/master/src/Regex.elm>,
<https://raw.githubusercontent.com/elm/url/master/src/Url/Parser.elm>.

**What goes wrong, and what each case tells us.**

1. **The same text meaning two things, silently** (C#). With EF Core's old
   single `FromSql`, an interpolated string written in the call was
   parameters; the same string put in a variable first was plain text, an
   injection, with no error. EF Core 3.0 split the method in two as a
   breaking change **[web: efcore issue 10996]**. *For us:* picking by
   expected type is safe only if the plain-text reading is then a type
   error. It is: a `let` with no annotation gives a `Text`, and a `Text` is
   not a `Statement`. The type must never also accept a `Text` (§4.6).
2. **A conversion that runs later** (Haskell). `fromString` is called at
   run time, so a literal that isn't valid fails when reached, or loses
   data: ByteString's "truncates multi-byte characters to octets" **[web:
   <https://hackage-content.haskell.org/package/bytestring-0.12.2.0/docs/Data-ByteString-Char8.html>]**.
   A literal with nothing fixing its type is ambiguous **[web: GHC guide]**.
   *For us:* the check runs in the compiler, and nothing known means `Text`.
3. **A way round, in every SQL library** (the last column). *For us:*
   none, and the mechanism itself must have none (§4.6, question 3).
4. **Checking against a live database** (sqlx, the F# provider, doobie's
   `.check`): builds need a server, or a folder of query data kept fresh.
   *For us:* the literal's check reads the text only. A schema check is a
   separate command (postgres.md §7).
5. **A bad literal that becomes a harmless-looking value** (Elm):
   `Maybe.withDefault Regex.never <| Regex.fromString "[a-z]+"` is the
   documented idiom, so a wrong pattern matches nothing, silently **[web:
   Regex.elm]**. That is what having no feature costs for regular
   expressions.
6. **Slow builds.** sqlx: "compile-time verified queries do quite a bit of
   work at compile time" **[web: sqlx README]**; Swift's redesign measured
   20 to 30% slower on some benchmarks **[web: SE-0228]**. *For us:* §6.

Swift's design is the closest to this one: the expected type picks the
meaning, and a hole is a call the type's author wrote, so what a hole may
hold is decided per type **[web: SE-0228]**. The difference is that Swift
runs nothing at compile time: a GRDB statement with an unclosed quote fails
at run time. Idris is the closest on that side: a literal is a call that
can demand a proof.

## 3. How numerals do it here

From docs/syntax.md, "Numerals", "`Fin` literals" and "Ring literals":

- A numeral checked against `SafeNat` is `{ value = 10, fits = byComputing }`;
  out of range is `E-SAFE-LITERAL`. Against `Fin n` it is `Fin.ofNatLt n k
  byComputing`; too big is `E-FIN-LITERAL` ("7 isn't below 5, so it can't
  be a `Fin 5`"). Against a type with a `CommutativeRing` instance it is
  the instance's `ofNat k`.
- "Only an expected `Fin` makes a numeral one": with nothing expected it is
  a `Nat`. "The type picks the numeral, never the reverse."
- A `new type … with literals` lets a numeral *or a text literal* be the
  constructor applied to it (`def timeout: Seconds := 30`), opt-in (D3829).
  "A variable of the base type is never converted." The opt-in is recorded
  as a definition `T.%literals`, a name no program can write.

So three of the four parts exist: the expected type picks; the term is an
ordinary call with a computed proof; a refusal has its own code and a
sentence. Text is already a literal for `with literals` types, with no
check. The new part is that the *library* supplies the check and the
message, where for numerals the compiler knows each type.

## 4. The design

### 4.1 What a type offers

```
type Text.Mistake = { piece: Nat, at: Nat, length: Nat, message: Text }

interface Text.Literal (t: Type) (hole: Type) = {
  read: (fixed: List Text) → Result (List hole → t) Text.Mistake
}

interface Text.Holds (hole: Type) (a: Type) = { hold: a → hole }
```

- `fixed` is the literal's text between its holes: one more text than
  there are holes, so `"a${x}b"` is `["a", "b"]` and a literal with no
  holes is one text.
- `read` is run by the compiler. An `Err` is the compile error. An `Ok` is
  a function from the holes' values to the value, run when the program
  runs.
- `hole` is one type for all of a literal's holes; `Text.Holds hole a`
  says a value of type `a` can go in one. A statement's `hole` is a small
  type of its own ("a value to send, or a statement to join in"), with
  `Holds` instances for every `Sql.Column` type and for `Statement`.
- A type without holes (`Date`, `Uuid`, a regular expression) declares no
  `Holds` instance, and a `${…}` in its literal is an error (§4.4).

Because the result of `read` is the type's own value, it can carry proofs:
a `Date` with `month ≤ 12` as a field is built by `read`, which has the
evidence in hand. Because `read` returns a function, the fixed text is
parsed once per literal, not once per value **[guess: needs the constant
hoisted; constant-hoisting.md]**.

### 4.2 Where a literal is recognised

Only where the expected type is known and its head is a type with a
`Text.Literal` instance. Then, and only then, the rule applies. Otherwise
the literal is a `Text`, built as today, by the code that builds it today:
expected `Text`, nothing expected (`let q := "…"`), or a type variable not
yet solved. So no existing program changes meaning **[guess: by
construction; a test would be the hash snapshots not moving]**.

"Expected" is what it is for numerals: an annotation, a parameter's type, a
field's type, the other operand of `==`. An `if` or `match` passes its
expected type to its arms, so `if open then " and status = 'open'" else ""`
is two statements where a statement is expected.

A text pattern (`| "def" => …`) at such a type is refused: a pattern
compares, and these types decide their own equality.

### 4.3 The exact desugaring

`"select owner from parcels where id = ${id.value} and owner = ${owner}"`
checked against `Statement`:

```
Text.Literal.%of
  ["select owner from parcels where id = ", " and owner = ", ""]
  byComputing
  [Text.Holds.hold id.value, Text.Holds.hold owner]
```

with, in the library,

```
def Text.Literal.%of [literal: Text.Literal t hole] (fixed: List Text)
    (fine: (literal.read fixed).isOk = True) (holes: List hole): t
```

The steps:

1. Find `Text.Literal Statement ?hole` as any `auto` instance is found;
   that fixes `hole`.
2. Run `read fixed`. `Err mistake`: report `E-TEXT-LITERAL` (§4.5), stop.
3. Check each `${e}`: infer `e`'s type `a`, find `Text.Holds hole a`. None:
   `E-TEXT-HOLE` under that hole, listing the types that have one.
4. Emit the call. The proof is made as `byComputing` makes one, which
   already works through an abstract type's sealed functions on closed
   values **[run: §1, item 5]**.

`"2026-12-25"` checked against `Date` is `Text.Literal.%of ["2026-12-25"]
byComputing []`.

**What the kernel sees:** an application of a library definition to two
list literals and a proof. No new term form, no new rule, nothing for
docs/core.md.

### 4.4 What `${…}` means

It means what the type's `Holds` instances say, and never `Show`:

| Type | A hole holds | It becomes |
|---|---|---|
| `Text` (today, unchanged) | any type with `Show` | text, spliced |
| `Sql.Statement` | a `Column` type; a `Statement` | a parameter sent apart; a statement joined in with its parameters |
| `Html` | `Text`; `Html` | escaped text; markup joined in |
| `Date`, `Uuid`, `Regex`, a decimal | nothing | `E-TEXT-HOLE`: "a `Date` is written without holes" |
| an address pattern (`Route.on`) | nothing; its own `{id:Nat}` is part of the fixed text | |
| a link (`Link`) | a type that prints as one segment | a segment, percent-encoded |

The last two rows are the address case: the *pattern* a route listens on
has holes that take a value from a request, which is the type's own
notation inside the text, read by `read`. A *link* to an address has holes
that hold a value now, which is `${…}`. Both are the same feature.

One spelling, `${…}`, with the type deciding its meaning. A reader sees the
type in the function called (`Sql.query "…"`), as with a numeral.

### 4.5 A message that points at the character

`read` answers `{ piece, at, length, message }`. The compiler turns
(`piece`, `at`) into a place in the source: the literal's pieces have
spans, and within a piece each character has one (an escape such as `\n` is
two source characters; a `"""` block drops its indentation). The lexer made
both mappings once already **[guess: that they are kept or cheap to
redo]**. The message is:

```
[E-TEXT-LITERAL] Error: this isn't a `Date`
   │
 8 │ def boxingDay: Date := "2026-13-26"
   │                              ─┬
   │                               ╰── the month is 01 to 12
```

The first line is the compiler's, the label is the library's. Each message
is the library author's work, as routing.md noted; the difference from
today is that there is a place to put it.

### 4.6 A type that can't be built from text at run time

Three walls, two of which exist:

1. The type is an `abstract type`: no building from parts outside its home
   (`E-ABSTRACT`) **[run: postgres.md §2]**.
2. The home declares no function from `Text`. (A type that wants one,
   `Date.read: Text → Option Date`, declares it: that is the type's
   choice, and right for a date.)
3. New: `Text.Literal.%of` can't be written in a program, as
   `T.%literals` can't today, and `read` can't be reached through the
   instance: `Text.Literal` is itself abstract, built with
   `Text.Literal.reading read`, its field unreadable outside the library
   (`E-ABSTRACT`). So an instance can be declared by anyone and used by the
   compiler only.

Then for a `Statement`, the only fixed text is text in the source, whatever
a program does; §1's deliberate way round is gone because there is no
proposition to prove at run time.

### 4.7 Editors, highlighting, formatters

- **Formatters:** no new syntax and no new token, so the Rust formatter and
  `tools/fmt` read and print these literals as they do now, and the proved
  slices are untouched **[guess: neither depends on a literal's type]**.
- **Hover** on the literal shows its type (`Statement`), as on any
  expression. This matters more than usual, since the quotes look like
  text.
- **Highlighting** by grammar can't know the type. The language server
  can: a semantic token for "a literal that isn't a `Text`", and for a
  hole. Colouring the SQL inside is an editor matter (an injection grammar
  keyed on the function's name), not ours; C# does it with an attribute on
  the parameter **[web: C# interpolated strings page]**.
- **Errors while typing:** an unfinished literal is refused by `read` on
  every keystroke; that is one diagnostic under a few characters, and
  nothing else in the file depends on it. An address is the exception,
  since a handler's type is computed from it: a half-typed address gives a
  type error on the handler too. The rule "report the literal's error and
  suppress errors that mention the same call" is stage 3.

## 5. The three, as they'd read

In full in [with-the-feature.sw.txt](checked-text/with-the-feature.sw.txt).

```
def find (id: ParcelId) (owner: Text): {Sql} List Parcel :=
  Sql.query "select owner, postcode from parcels where id = ${id.value} and owner = ${owner}"

def mine (user: UserId) (onlyOpen: Bool): Statement :=
  let filter: Statement := if onlyOpen then " and status = 'open'" else ""
  "select * from parcels where owner = ${user.name}${filter}"

def christmas: Date := "2026-12-25"

Route.on Get "/parcels/{id:Nat}/events/{seq:Nat}" (id seq => Handlers.event (ParcelId id) seq)
```

The address line is unchanged from routing.md's candidate C. With the
feature, `Route.on`'s parameter is an `Address` (abstract, its pieces
already read) and not a `Text` with a proof beside it, so `Pattern.pieces`
is run once, and the handler's type is `address.Handler h`. That needs a
sealed function to compute in a *type* on a closed value, which is finding
1 again in another place **[guess: not tried]**.

## 6. Cost of checking

[run] 50 statements, each a 690-character literal, checked by `fine`
(three scans) and `places` (a split): `check --no-cache` of that namespace
with its two dependencies took 5.9 s and 6.0 s; the two dependencies alone
took about 4 s; the same 50 literals as plain `Text`, 0.8 s and 1.7 s. So
about 2 s for 50, 40 ms a statement, 60 µs a character. One machine, two
runs, other lanes running: a size, not a measurement.

A real check (a SQL tokenizer, a regular expression's parser) does more per
character **[guess: 3 to 10 times]**. A service with 200 statements would
then pay tens of seconds on a cold check and nothing on a cached one, since
a literal is checked with its declaration. If that is too slow, the answer
is the compiler's evaluator (checker-evaluation.md), not a weaker check.

## 7. Stages

| Stage | What | Shows | Lane-hours **[guess]** | Stop if |
|---|---|---|---|---|
| 0 | Two fixes to `auto`, no new feature: (a) an `[auto]` proposition computes through sealed functions on closed values, as `byComputing` does; (b) `E-AUTO-FALSE` on `f x = v` says what `f x` computed to: "`problem "2026-13-01"` is `Some "the month is 01 to 12"`" | `Date.of "2026-13-01"` and `Route.on … "/parcels/{id"` with the library's sentence; the check back inside the home | 2 to 3 | (a) turns out to need a change to how sealing works, not to `auto`: back to a note |
| 1 | The rule without holes: `Text.Literal`, `Text.Mistake`, `%of`, `E-TEXT-LITERAL` with the place; a `${…}` at such a type refused. `Date` (or `Uuid`) in std as the first user. Guide and docs/syntax.md | `def d: Date := "2026-13-26"` with the message of §4.5 | 3 to 4 | the place can't be found from the lexer's output without reworking it: ship with the whole literal underlined, file the rest |
| 2 | Holes: `Text.Holds`, `E-TEXT-HOLE`, the abstract `Text.Literal`. `Sql.Statement` as the first user (postgres.md stage 4) | §5's `find` and `mine`; refused.sw's last definition no longer expressible | 3 to 4 | instance search can't fix `hole` from `t` alone: make `hole` a field, or one fixed type per literal type declared with the instance |
| 3 | Editors: the semantic tokens, the note on `Text`-where-`Statement`-expected, quieter errors on a half-typed address | the playground | 2 to 3 | |

Stage 0 stands alone and helps every `[auto]` check, not only these. Stages
1 and 2 can be one lane if SQL is the first user; alone, stage 1 buys
positions and shorter spelling for dates and addresses, which is pleasant
and not necessary.

**When it isn't worth it.** If the service's first version has no database
(the common brief's plan), nothing needs stage 2 yet, and after stage 0
nothing needs stage 1: `Date.of "…"` and candidate C's addresses are fine.
The feature earns its place the day there is a type whose values *must*
come from the source: `Sql.Statement`, then `Html`.

## 8. Questions for Matt

1. **Build it, and when?** *Recommend: stage 0 now; stages 1 and 2
   together, when the SQL library reaches its statements.* The problem:
   today's best (§1) leaves SQL with `?` and a list, and one deliberate way
   to put a request's text in a statement. The change: §0's rule. What it
   does: `Sql.query "… where id = ${id.value}"`, and injection has no way
   in. If "not at all": stage 0 still, `Statement.of "…?" […]` stays, and
   the guarantee is "you'd have to try".
2. **Does the expected type alone pick the meaning, or a prefix?**
   *Recommend: the expected type, as numerals.* `Sql.query "select …"`
   against `Sql.query sql"select …"` (Scala, JavaScript, Lean use a
   prefix; Swift, OCaml, C#, Haskell and Idris the type). The type is how
   `10` becomes a `SafeNat` here, needs no new syntax or formatter work,
   and its known failure (C#'s, §2) is a type error for us. The cost: the
   quotes alone don't say what the literal is, and `let q := "select …"`
   followed by `Sql.query q` is refused until the `let` is annotated; the
   message says so. A prefix would make that visible and costs a token in
   the lexer, both formatters and the proved slices.
3. **No unchecked way in, in the mechanism itself?** *Recommend: none.*
   Every SQL library in §2 has one (`Fragment.const`, `#$`, `sql.unsafe`,
   `AssertSqlSafe`, `FromSqlRaw`) and warns against it in its own
   documentation. With `%of` unwritable and `Text.Literal` abstract
   (§4.6), a type that wants a run-time door declares a function for it
   (`Date.read`), in sight; a type that doesn't, has none. What is lost:
   SQL from a file or a table name from data needs its own typed answer
   (postgres.md §2's table), and a test can't hand-build a `Statement`.

Not asked, because it changes nothing built: whether `Html` and `Regex`
join std (later, their own papers); the address notation (routing.md's
question).

## 9. Findings worth tickets

1. **`[auto]` doesn't compute a sealed function on a closed value.**
   Outside `Today.Date`, `theorem shown: (Date.of "2026-12-23").show =
   "23.12.2026" := byComputing` checks, and `needs (Date.of "2026-12-23")`
   with `[auto ok: d.show = "23.12.2026"]` is `E-AUTO-STUCK`, whose note
   says the functions "compute only on values with no variables in them"
   about a value with none **[run]**. Inside the home the same call in a
   `test` is stuck too ("`Date.problem` is opaque"). Stage 0 (a).
2. **`E-AUTO-FALSE` hides what was computed.** "`problem "2026-13-01" =
   None` is false" when the left side is `Some "the month is 01 to 12"`
   **[run]**. Stage 0 (b).
3. **`E-AUTO-STUCK` on a spliced text prints the check's insides**: a note
   of 300 characters of `Text.containsChars … foldLeft … succIf` **[run]**.
   When the stuck value is an interpolated text, "this text has `postcode`
   in it, which isn't known until the program runs" would say it.
4. **A def returning `Prop` in an abstract type's home can't be decided**:
   `def Fine (sql: Text): Prop := (…) = True` used as `[auto fine: Fine
   sql]` was `E-AUTO-NONE`, "no way to decide", on a literal **[run]**;
   routing's same shape outside a home worked. Likely finding 1 again.
5. **A type error is reported and the failed `auto` beside it is not**
   (`{id:nat}`, §1 item 4; routing.md has it too). Reporting both, the
   `auto` first, would have named the mistake.

## 10. What I couldn't verify

- Everything in "with the feature": not built, so the messages in the
  second column of §0 are written, not produced.
- That instance search can find `Text.Literal Statement ?hole` with `hole`
  unknown. `ToList (c) (item)` in std has the same shape, which suggests
  yes **[guess]**.
- That the lexer's character positions survive to where the literal is
  elaborated. Today the syntax crate lowers `"a${x}b"` to `++` and
  `Show.toText` before the elaborator sees it (`Expr::Interpolated`,
  crates/syntax/src/lower/exprs.rs **[read, not run]**), so the pieces
  would have to be kept or recovered from that chain.
- That neither formatter nor the proved slices are affected.
- The lane-hours: guesses, from the size of the `with literals` and `Fin`
  literal code, not from a similar finished lane.
- From the web survey, not confirmed on a primary page: that Lean has no
  class for text literals as `OfNat` is for numerals (one forum remark);
  that Idris's proof-carrying `fromString` works for text as its docs show
  for numbers; whether hasql-th's compile-time check needs a database;
  that Unison and Elm have no interpolation (issue trackers seen in search
  results only); OCaml's rule for typing a literal as a format (a forum
  thread, not the manual); the editor support and error positions of
  nearly every system, which the survey ran out of time for.
- The cost figure is one pair of runs on a busy machine.
