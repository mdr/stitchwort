# Trial 7: a shared address book, from the guide alone

25 Dec 2026, started 18:18:31. The nine steps were working on a real PostgreSQL 18.7 at 18:29, ten minutes in; the proofs were done at 18:54.

## Verdict

An ordinary service of this kind can be built from the guide, all nine steps, and what came out behaves correctly on a real database, under odd input, with two copies of it racing. What an ordinary service needs and has to make for itself is a PATCH field that tells null from left out (the obvious codec loses data without an error), a text search, and an `in (…)`; the rest is repetition.

**Measured** means I ran it; what I only guess is marked *guess*. Nothing from the repository's own instructions, part of which was in my context, was used for the language or the library. They may have made me quicker in one general way: I expected `doc` and `search` to be worth using.

## The nine steps

"Failed checks" counts runs of `check` or `test` that ended in an error of mine or a failed expectation, not single messages. Steps 4 to 8 were written in one file and checked together, so their failures are shared.

| Step | Time | Failed checks | How it went |
|---|---|---|---|
| Setup: project, migrations, `schema`, PostgreSQL | 18:19-18:22 | 0 | Easy. The first check of a new folder took 40 s, later ones 1-10 s |
| 1. People, teams, role on the link | 18:22 (with 2) | 2 for steps 1-2 | Easy. A role needs a codec for JSON and another for the column (finding 7) |
| 2. Contacts, nested addresses, unique e-mail | 18:22 | with 1 | Easy. `unique (team, email)` with a nullable e-mail is right in the model and in PostgreSQL |
| 3. PATCH | 18:23-18:25 | 3 | **Possible but awkward** (finding 1) |
| 4. List: paging, sort, search, filter, link | 18:25-18:28 | 2, shared by 4-8 | Paging, sort, filter and link easy; search **awkward** (2, 3); six parameters **awkward** (5) |
| 5. Tokens, 401, 403, 404 | same | same | Possible, by hand (6) |
| 6. Version, 409 | same | same | Easy: read, compare and write in one transaction |
| 7. Import | same | same | Easy; two loops of `or`s for want of `in` (4) |
| 8. Report | same | same | **Possible but awkward**: four queries, one of them SQL text (8) |
| 9. Log, settings, stop, health | 18:25-18:28 | 1 | Easy; the log line is made by hand (9) |
| Tests on the model | 18:27-18:28 | 2, both mostly my expectations | Easy. 8 tests, about 10 s |
| Real PostgreSQL and odd input | 18:27-18:29, again 18:54-18:57 | 0 | No fault found in the library's answers but the two in finding 10 |
| The rule, for every handler that writes | 18:30-18:54 | about 30 | Done, but for one call (11) |

Nothing was "not possible".

The code: 1,451 lines. Data 217, wire types 180, handlers and routes 469, generated schema 97, migration program 10, tests 144, proofs 334.

### Where I left the typed queries

- **The contact changed last in each team** is SQL text (`latestText`): `select distinct on (c.team) … order by c.team, c.changed desc, c.id desc`. The pipes have no "first row of each group", and no window function.
- **"Name contains"** is a hand-made `Sql.Test` with raw SQL in it (`holding`), because there is no such test.

## Missing or awkward, by how much it matters

### 1. PATCH: null and left out can't be told apart, and the obvious codec loses data silently

No type in the library says "left out, null, or a value", and I found nothing in the guide. Three attempts (`seventh-database-trial/absent.sw.txt`):

```
type Nested = { note: Option (Option Text) := None }        -- @[json]
{"note":null}  →  Ok { note = None }                         -- the same as left out
{"note":"x"}   →  Err "expected null or a list of one item, found \"x\""
```

```
type Change (a: Type) = | Keep | Clear | Set (value: a)
instance Change.json [auto inner: Json.Codec a]: Json.Codec (Change a) :=
  Json.Codec.via Change.toOption (value => Ok (Change.of value))   -- Keep and Clear both written as null
@[json]
type Patch = { note: Change Text := Keep }

{}  →  left:  Ok { note = Clear }
       right: Ok { note = Keep }
```

The second is the dangerous one. The default is `Keep`, the key is left out, and the answer is `Clear`: the default is kept as the JSON it is *written* as and read back from that. It compiles with no warning. In a service, `PATCH {"phone": "1"}` would wipe the note, the e-mail and every other field. Only a test showed it to me.

What works is to write `Keep` as some JSON that isn't null: mine is `{"keep": true}`, which a client can now send, and which exists only to get past this.

I would have liked:

```
type ContactPatch = { version: SafeNat, name: Json.Patch Text, email: Json.Patch Text, … }
new.email = patch.email.on contact.email
```

Apart from such a type, a default that doesn't read back as itself should be an error at the `@[json]` mark: the compiler has both values.

### 2. No search in text

There is no `contains`, `startsWith`, `like` or `lower` for a column, and checked SQL text allows no functions either. The way out, which the guide doesn't mention (I found the record's fields with `doc Sql.Test`):

```
def holding (part: Text): Sql.Test Text := {
  pieces = subject => [Raw "strpos(${subject}, ", Hole (Words part), Raw ") > 0"],
  truth = text => Some (text.contains part)
}
```

Nothing compares the two halves: a wrong `strpos` would pass every model test and every proof. I wanted `|> .where .name (Sql.containing part)`, with an option for ignoring case.

### 3. "Ignoring case" means A to Z

`Text` has `toAsciiLower` only, and the database's `lower()` can't be reached. So there is a stored column `folded` that every write must fill, and `?q=JOSÉ` doesn't find `José Ñandú` (measured). For an address book that is a real fault, and I had no way round it inside the library.

### 4. No `in (…)`

Fetching the children of a page of rows is the commonest second query there is. Mine is a chain of `or`s:

```
def isOneOf [auto stored: Sql.Stored a] [auto same: DecEq a] (field: FieldOf row a) (xs: List a):
    Option (Sql.Condition row) :=
  match xs with
    | [] => None
    | [x, ..rest] => Some (rest.foldLeft ((Sql.is x).on field) (sofar y => sofar.or ((Sql.is y).on field)))
```

It gives an `Option`, since there is no condition that is always false, so each of its four callers has a `match` for "none". The import asks in chunks of 100 to keep the statement short. I wanted `|> .where .contact (Sql.isIn ids)`, true of nothing for an empty list, as one array parameter.

### 5. Six parameters of a path are a left-nested tuple

```
def Paths.list: Path (((((Nat, Option Sort), Option Text), Option Bool), Option Nat), Option Cursor) := …
Route.on Get Paths.list ((((((team, sort), part), hasEmail), limit), after) => listContacts me team sort part hasEmail limit after)
Paths.list.link (((((team, sort), part), hasEmail), limit), Some (contact.cursor order))
```

A reviewer would ask for this to be redone, and I don't know how to: I found no way to make a path that carries a record. Two parameters of the same type side by side can be swapped with nothing noticing. I wanted a `ListAsk` record for the path's value, as `Sql.Shape.of … |> .column` gives a row.

### 6. Signing in is all by hand, and the lint argues with it

There is no helper for a bearer token, though every service has one. Mine takes the header, strips `Bearer `, hashes, looks up and refuses (`signedIn`). Around it:

- Two routes need no sign-in, so `respond` matches on `request.path` before the routes. There is no way to say of a route "this one is open".
- The look-up of the token is a read outside the handler's transaction, so every handler that writes gets `L-SPLIT-TRANSACTION`. For signing in that is ordinary, and I had to put `@[allow "split-transaction"]` on the function the lint is most useful for.
- A 401 should carry `www-authenticate`. `Http.refuse` takes no headers, so it needs an `ApiError` written out; I left it off.
- `Crypto` and `Entropy` gave me all I needed (32 random bytes, SHA-256), but no guide chapter leads to them. I found them with `search`.

### 7. A closed set of words is written three times

`Role` as plain JSON (`"owner"`) needs a codec by hand, since `@[json]` on constructors gives `{"tag": …}`. As a column it needs `Sql.Stored.through`, whose reading side must take every text, so an unknown role in the database has to become *something* (mine becomes `Reader`, the least powerful). And the migration has the `check (role in (…))`, which the model doesn't know. I wanted `@[json.words] type Role = …`, used by the column too, with a failure for a word it doesn't know.

### 8. A group gives one total

The report needs, per team, a count, a count of those with an e-mail address, and the latest contact. A group carries one total, so it is a query for the teams, two grouped queries, one query in SQL text and three look-ups in maps to put them together. In SQL this is one statement. I wanted `|> .groupBy (Sql.the .team) (Sql.count, Sql.the .email |> .counted)`, and "the first row of each group, in this order".

### 9. A log line for each request

The guide says plainly that there is none built in. Mine wraps `Http.outcome`, which is good to have: it tells a refusal from a failure and gives the reason. `Duration` has no `minus`, so the time taken goes through `toMillis`. What the server answers before my function is called (413, 417, a bad address) never reaches the log, and those are the ones an operator asks about.

### 10. Smaller things in the HTTP part

- **`curl` with a body over 1 MiB gets `417`** (`Expect isn't supported`), because curl sends `Expect: 100-continue` for these. Measured with a 1.67 MB import; `-H 'Expect:'` helps. It is the first thing a user of the import endpoint will meet, and the guide doesn't mention it.
- **Unknown fields are ignored without a word.** `PATCH {"version":2,"emial":null}` answers 200 and raises the version, having changed nothing. So does `?lmit=1` for a list. I found no strict option. For a PATCH a misspelt name should be a 400, or at least it should be possible to ask for that.
- **`?q=`** with nothing after it is a 400 (`q: expected text, got ''`). A search form sends exactly that.
- **One request at a time.** The guide says so. An import of 1,000 contacts, each with an address, held up everybody for 1.15 s here, and one of 1,000 on a fuller table for 2.7 s.

### 11. The proofs: done, but the way there was mostly guessing

The rule, `Db.Homed`, is proved for every handler that writes: sign-up, new team, letting a person in, adding, changing and deleting a contact, and the import with its loop inside a loop. `audit`: 38 theorems, all passed. In order of what they cost me:

- **The write with the interesting foreign key had no law.** The library says that rows pointing *at* a written table stay good. I found nothing that says a saved row's *own* references are there, which is what "a contact belongs to a team there is" asks, and what a foreign key is for. `settlePresent` in `Rule.sw` proves it for any table. It belongs in the library.
- **`match ran: write.onModel way now` needs `rewrite ran` in its arms in some handlers, must not have it in others**, and works either way in more. The goal shown is the same `(match … with …)` in both, so I tried each. In `editContactAtSteps` the message for the superfluous one was good ("drop the `rewrite`").
- **A missing `rewrite` costs minutes.** With it left out of one arm of `addContactAtSteps`, the error is printed within a few seconds, and then the checker goes on "trying another way". Earlier runs of the same mistake were stopped at 60 s, still going; one left to run had passed 1,000,000,000 evaluation steps, a tenth of its limit, when I stopped it. The error is right there from the start, but the command doesn't come back, so a script or an editor that waits for the end waits too. I ended up putting `timeout 40` before every check.
- **The handlers had to be cut up to be proved.** The laws are about functions, so what comes after a write had to have a name: `createdWith`, `changedWith`, `importRow`, `importRows`, `checkedImport`, `addContactAt` and `editContactAt` are in the service because of the proofs. Some read better for it; three functions for one import don't. The transaction's end couldn't be written in the proof as a lambda either: `(saved now way kept => byComputing)` is refused, and the same as a separate theorem is accepted.
- **`saveAddresses` had to be given an ability it doesn't use.** `{Sql Db, Fail}` can't be used with `Sql.Steps`, which wants `Throw` too; the message is a type mismatch that doesn't say so.
- **`(xSteps …).keeps before`** works for three of the handlers and for two, with the same shape, is refused: ``expects `Sql.Steps _rule (x => _service x)` here, but this has type `Sql.Steps Db.Homed (_ => signUpWith token new)` ``. Written with `[service := () => …]` it passes. The message doesn't say that.
- **`Entropy` can't be got through.** `Sql.outcome` takes `Sql`, `Throw` and `Fail`, `outcomeAt` the clock too. For sign-up, which makes a token, the theorem is about the part after the token (`signUpWith`), for any token. For the same reason a theorem about the whole of `respond` can't be stated the way chapter 15 does it (*guess*: I didn't try).

Chapter 15's ways for short handlers (`cases` with everything that decides named) ran out of steps on these: `cases took more than 20,000,000 evaluation steps`.

### 12. What a reviewer would say of the code

- `if … then refuse` as the last line of a block needs `else ()`; before the last line it doesn't.
- Copying records field by field: `Address` to `AddressBody` and back, `NewContact` to `Contact`. There is no "the fields these two share".
- Types like `Sql.Ordered Db (Sql.Joined Member Person) (Sql.Joined Member Person)` say the same thing twice, on every query that is given a name.
- `row.left.role`, `row.right.name` after a join: which is which has to be remembered.
- `import Book.Data (..)` brings the types but not `People.table`; that takes `import Book.Data (People, …)` as well.
- Beside the typed languages I know, the handlers are about as long, and the queries and routes are longer only where a finding above says so.

## Wrong or misleading documentation

1. **"No comparison in constant time in the library."** Said by chapter 6 (line 257), chapter 13 (line 312) and the `Secret` entry of `syntax.md` (line 1099). `Crypto.sameBytes` is one, and `syntax.md` itself lists it at line 1269.
2. **Nothing leads from the guide to `Crypto` and `Entropy`**, though tokens and passwords are the usual reason to come to them. I'd expect a section "Signing in" in chapter 14: make a token, keep its hash, look it up, 401.
3. **`syntax.md` says that an `Option` field with a default writes `None` as null**, but not what follows for a type of one's own with a default (finding 1).
4. **Chapter 14 doesn't say what to do when a test or a function is missing**: neither the hand-made `Sql.Test` nor that SQL text allows no functions.
5. **Hints that lead astray**: an unknown type parameter `a` suggests `import Std.Sql.Example (a)`; `Left` and `Right` are said not to be Stitchwort names, and `Std.Either` has both.
6. **Chapter 15** covers handlers with one transaction and one loop. A write followed by a loop of writes (a row and its children, as in chapter 14's own order and lines) needs `Sql.Steps.bind`, which I got from `search`, not from the chapter.
7. The doc of a path with many holes says its values come "in order", not that they nest to the left.

## What went well

- **Migrations and the schema tool** worked the first time, and `tablesFit` shows at compile time that the tables are the migrations'.
- **Model tests run the whole service**, routes, sign-in and paging included, in seconds and without a database. After they passed, the real database held no surprise.
- **Messages from the compiler** nearly always named the cause and often the fix, imports above all.
- **Odd input was handled with no code of mine**: quotes, SQL in a name, emoji and right-to-left names came back unchanged; not JSON, a number for a text (``name: expected text, found 7``), a lone surrogate, very deep JSON and an empty body gave 400; U+0000 gave 422; a huge id 404; 9 MB 413.
- **Paging**: the cursor is a typed value in the path, and the next page's link comes from the same path. A walk in pages of 100 returned all 1,003 contacts, 9-10 ms a page.
- **Transactions**: two copies of the service were sent a change from the same version at once, ten times over. Each time exactly one got 200 and the other 409.
- **Failure and stopping**: with the database stopped, health is 503 and the reason is only in the log; when it was back, the service reconnected by itself. SIGTERM in the middle of an import let it finish (201, all 1,000 saved), and then the process ended.
- **Speed**: import of 1,000 contacts with addresses 1.15 s; a bad import refused in 0.2-0.3 s with the rows named; report 3-5 ms with 1,000 contacts, 17 ms for a first request with 2,000. The program is built in 11 s to 24.6 MB, and held 171 MB of memory after a few imports.
- **SQL text checked against the schema** at compile time, with its meaning beside it for the tests.
- **The laws for loops** (`forEach`, `mapThen`, `flatMapThen`) fitted the import as it was, once each turn had a name.

## Not done

- A theorem about the whole of `respond`; `www-authenticate`; a model test of two edits in every order (the race was run on the real database instead).
- No load test: every time above is of single requests, on a machine doing other work.
