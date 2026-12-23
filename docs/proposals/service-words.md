# What a service says to a client and to its log, and what it must never say

**Status:** 23 December 2026. A paper lane for SW-7783 (the words for a
failed proof field), SW-7633 (derived printing shows a password) and
SW-7657 (a `new` type's `.value` is public). Nothing in the compiler or
std changed.

How claims are marked: **[run]** run tonight with the compiler of
tonight's `main`, on the samples in [service-words/](service-words/)
(`stitchwort test span.sw`; in `secret`, `stitchwort test App`);
**[read]** read in this repository; **[web]** read tonight on the page
cited, through a research agent that summarises pages; **[guess]** mine.
**Decided** is Matt's; **proposal** is mine.

## 0. The page that stands alone

**The problem.** A service speaks to two audiences, and today it says the
wrong thing to each.

- *To a client*, when a value breaks a type's rule, it sends the rule's
  source: ``wanted: `Span` needs start.value < finish.value ∧ finish.value
  ≤ 1440`` **[run]**. The author has no way to say "a booking must end
  after it starts".
- *To its log*, a failed test and anything else that prints, it shows
  whatever a record holds. `{ user = "ada", password = "hunter2" }` and a
  request's `authorization: Bearer abc123` both print in full **[run]**.

**What was found.** The second problem is smaller than its tickets say.
`abstract type` (**decided**, D3867, built) already gives a secret that
can't be printed, compared with `==`, turned into JSON or read except by
its home's one function, with no language change. Six ways to leak one
are refused today, and a `Secret` of about 20 lines reads a password from a request
body, prints as `***` inside any record and writes `"***"` if it is ever
sent **[run: secret/, 6 tests; refused.sw.txt]**. SW-7657 is answered by a
feature decided on 2 December.

**The proposals.**

1. *Words for a rule are written beside the rule.* An attribute on the
   proof field, with the record's own fields quoted in it:

   ```
   @[json]
   type Span = {
     start: SafeNat,
     finish: SafeNat,
     @[says "a booking must end after it starts"] ordered: start.value < finish.value,
     @[says "a booking ends by midnight, and ${finish} is past 1440"] sameDay: finish.value ≤ 1440
   }
   ```

   One rule a field, so each has its own words and its own name
   (`ordered`), which travels with the refusal as a code a form or a
   client can act on. The same refusal serves JSON bodies, query holes
   and forms, because it is made where the type is described, not in the
   JSON library (§2).
2. *`Std.Secret`, as an abstract type, now.* About 20 lines of std and a
   page of the guide; no compiler work. Std's own leaks are closed in the
   same lane: a printed `Http.Headers` masks `authorization`, `cookie`
   and their kin (§3).
3. *Three rules for what is said to whom* (§4): a client is told only
   words an author wrote, about the client's own input; a 500 never says
   why (already so **[read]**); a log may say more, but never a `Secret`.

**What is not proposed.** A mark before any type may print. That was
D4182, and Matt put it on the backlog; nothing here reopens it. A
password typed as plain `Text` still prints; `Secret` is something an
author chooses.

**Questions for Matt** (§5): how the words are written (the attribute, or
a function the type owns); and whether a secret may have a JSON reader
with a masking writer.

## 1. What was already decided or assumed

| Source | What it says | Still true? |
|---|---|---|
| interfaces.md, stage 6 | `Show` is derived for every data type and record; proof fields are left out **[read]** | Yes. It is why a password prints |
| D3867, abstract-types.md; docs/syntax.md | `abstract type`: outside its home, no building, reading, matching or updating. "No derived `Eq`, `Show`, `Ord`, `Finite` or `Decide` instances: the home declares those it wants" **[read]** | Yes, built. This is the opaque type SW-7657 asks for |
| D4170, deriving-from-shape.md | Only marked types convert to JSON **[read]** | Yes. A record with a field that has no codec can't be marked |
| request-pipeline.md §4 | `type Secret = new Text` with its own `Show` printing `***`. Its gap 2: "`secret.value` is public for any `new` type, so `Secret` can't be made opaque in a program today" **[read]** | The gap was real for `new`, and is closed by writing `abstract type Secret = new Text` **[run]**. The paper didn't try it |
| service-crypto.md §4 | `abstract type Secret`, prints `***`, `secret.value` outside its home is `E-ABSTRACT`, no JSON mark **[read; run there]** | Yes; this note's sample is that design, with a reader for request bodies added |
| D4182 (SW-7633) | "Is a `Secret` that prints `***` enough, or should only marked types print?" Matt: "Don't worry about this for now. Put it on the backlog" **[read: the ticket]** | Not reopened here |
| D4171, D4175, declaring-marks.md | A library declares its own mark and its field options **[read]** | Decided; not built beyond JSON's |

## 2. Words for a rule (SW-7783)

Today the refusal is written by the compiler from the proposition's
source (`crates/syntax/src/marks.rs`: ``"`{}` needs {proposition}"``
**[read]**) and reaches the client as a 400's message. Four ways to let
the author speak, each on `Weight` and `Span`.

**A. An attribute on the proof field.**

```
@[json]
type Weight = {
  grams: SafeNat,
  @[says "a parcel weighs from 1 g to 30 kg, not ${grams} g"] ok: 0 < grams.value ∧ grams.value ≤ 30000
}
```

`Span` is on the first page. The text is an ordinary interpolated
literal, checked by the compiler in the scope of the record's earlier
fields: the generated reader is source in which those fields are already
bound **[read: deriving-from-shape.md §10]**, so `${grams}` needs no new
mechanism, and a field with no `Show` (a `Secret`) can't be quoted, which
is the right refusal. Several conditions in one field get one message.

**B. The field's doc comment is the message.** `--| A parcel weighs from 1
g to 30 kg.` above `ok`. It costs no syntax, but a doc is written for the
next programmer and a message for a stranger; an edit to a comment would
change what the service sends; and a comment can't quote the value.

**C. A function the type owns.**

```
def Weight.refusal (grams: SafeNat): Text :=
  if grams.value == 0 then "a parcel weighs something" else "30 kg is the most a courier takes, and this is ${grams} g"

def Span.refusal (start finish: SafeNat): Text :=
  if finish.value ≤ start.value then "a booking must end after it starts" else "a booking ends by midnight"
```

Found by its name, or named in an attribute. It can say anything: a
different sentence for each condition of one field, values quoted, words
chosen by size. Its cost is a second copy of the rule: nothing checks
that `Span.refusal`'s `if` agrees with the proposition, so it can blame
the wrong condition.

**D. A named hypothesis for each condition.** Split the conjunction:
`ordered: start.value < finish.value` and `sameDay: finish.value ≤ 1440`.
This works today, and the refusal already names only the rule that failed:
``wanted: `NamedSpan` needs finish.value ≤ 1440`` **[run]**. The field's
name is then a stable code for the rule. It gives no words by itself.

| | Own words | Quote the value | Several conditions, each with words | Can disagree with the rule | New syntax |
|---|---|---|---|---|---|
| A attribute | yes | yes | one message a field | no | one attribute |
| B doc comment | yes | no | one message a field | no | none |
| C function | yes | yes | yes | yes | none, or one attribute |
| D named fields | no | no | yes, as codes | no | none |

What others do **[web]**: Jakarta Validation is A, with the value
quoted: `@Size(min = 2, max = 14, message = "The license plate
'${validatedValue}' must be between {min} and {max} characters long")`
(Hibernate Validator 9.0 reference, chapter 4). Scala's iron is A at the
type level, `DescribedAs[Greater[0], "Should be positive"]`; refined's
default is our today, `Predicate failed: (-5 > 0).` (its README). Rust's
`validator` is A with D's code beside it: its error has `code`, `message`
and `params`. Rust's `nutype` is D alone: a generated error with a case
per rule, `UsernameError::NotEmptyViolated`, which the application turns
into words.

**Proposal: A and D together.** One rule a field; each field may carry
`@[says "…"]`. The refusal then has three parts, where today it has two:

```
{ "code": "bad_body",
  "message": "wanted: a booking ends by midnight, and 1500 is past 1440",
  "details": { "at": "wanted", "rule": "sameDay" } }
```

- `Described.Refusal` (`{ path, problem }` today **[read]**) gains `rule:
  Option Text`, the proof field's name.
- The attribute's name is user-visible language, so Matt's. `says` is my
  suggestion. It is not `json.says`: the words belong to the type, and the
  same refusal is produced for a database row or a setting.
- With no attribute, the words stay as today. A lint hint asks for words
  on a proof field of a marked type **[guess: an hour's work]**.
- C stays possible with no change: a type whose words need real logic
  writes its instance by hand, as `Secret` does in the sample.

**Does it serve `Hole.refine` and a form's errors?**

- *A hole.* `Hole.refine kind read show` takes `read: a → Option b`
  **[read: Http/Routes.sw]**: no words at all. For a path segment that is
  right, since a segment that doesn't fit is a 404 and not an error. For a
  query (`bad_query`, a 400) the words matter. *Proposal:* `Hole.of
  Weight`, a hole built from the type's description, whose refusal is the
  same `Refusal` with the same words. `refine` stays for types without a
  description.
- *A form.* A form wants every field's complaint at once, keyed by field,
  to show beside the inputs. Two things are missing: `rule` and `at`
  above give it the key; and reading stops at the first refusal, so with
  both rules broken only `ordered` is reported **[run]**. A reader that
  gathers refusals (`Result a (NonEmptyList Refusal)`) is a library
  change in `Described`, wanted by settings too (request-pipeline.md §4
  gathers them by hand). Worth a ticket; not needed for the attribute.

So yes: one device, because the words live in the refusal the description
makes, and bodies, holes, rows, settings and forms all read through it.

## 3. A secret (SW-7633, SW-7657)

**What the language already refuses.** With `abstract type Secret = new
Text` in a namespace `Vault`, and a program outside it **[run]**:

| The program writes | Today |
|---|---|
| `secret.value` | `E-ABSTRACT`: "its field `value` can't be read outside `Vault`", listing `Secret.of` and `Secret.reveal` |
| `"${secret}"`, when `Vault` gives no `Show` | `E-INSTANCE-NONE`: "`Show` isn't derived for `Vault.Secret`: it is abstract" |
| `"${config}"` for a record holding one | the same, "its field `proxySecret` has type `Secret`, which has no `Show` instance" |
| `secret == other`; `config == config` | `E-INSTANCE-NONE`: no `DecEq` |
| `Json.encodeText secret`, when `Vault` gives no codec | `E-INSTANCE-NONE`: no `Json.Codec Secret` |
| `@[json]` on a record holding one | `E-MARK-FIELD`: "`Secret` doesn't convert" |

**What others do [web].**

| | Hidden how | Printing | `==` | Serialising | Read by |
|---|---|---|---|---|---|
| Rust `secrecy` | a wrapper type | `Debug` prints `SecretBox<T>([REDACTED])`; no `Display` | none listed | reading yes for `SecretString`; writing is opt-in "to prevent exfiltration", by a marker trait | `expose_secret`, "the only method providing access to a secret"; wiped on drop |
| Scala 3 opaque types | "an abstract type that has nothing to do with" its representation, outside its scope | the representation's own; an opaque type can't redefine `equals` or `hashCode` | "universal equality is unsafe in the presence of … opaque types" | not prevented | whatever the scope exports |
| Scala `ciris` `Secret` | a class | `Secret(` first 7 characters of a hash `)` | | | `.value` |
| Haskell | "hide the (unsafe) constructors, and only export the smart constructors" | none unless an instance is written; `hercules-ci`'s `Sensitive` writes `<sensitive>` | by instance; `Sensitive` derives `Eq` | by instance; `Sensitive` derives `ToJSON` | `reveal` |

Sources: docs.rs/secrecy (`SecretBox`, `SecretString`, the crate's
source); docs.scala-lang.org (`opaques.html`, `matchable.html`, the
opaque types SIP); ciris's `Secret.scala`; wiki.haskell.org "Smart
constructors"; hackage `hercules-ci-api-core`, `Hercules.API.Sensitive`.
That a Scala opaque type's `toString` is its representation's was seen
only in a forum summary. A hash in the printed form, as ciris has, lets a
weak password be guessed **[guess]**.

Stitchwort's `abstract type` is Haskell's hidden constructor with one
difference that matters: nothing is derived unless the home asks, so the
safe state is the default. Scala's opaque types are the warning: hiding
the representation in the types while printing and equality stay those of
what is underneath.

**The smallest change: none to the language.** `Std.Secret` **[run, as
`Vault.Secret`]**:

```
abstract type Secret = new Text
def Secret.of (text: Text): Secret := Secret text
def Secret.reveal (secret: Secret): Text := secret.value      -- the one way to read it
instance Secret.instShow: Show Secret := Show.fromText (_ => "***")
instance Secret.instJson: Json.Codec Secret := …              -- reads text; writes "***"
```

- *Printed:* `{ port = 8080, proxySecret = *** }`, alone or inside a
  record, a list, a failed test's output **[run]**. The mask is there so
  that a record holding a secret can still be printed. With no `Show` at
  all, `Config` could not be logged or shown in a test.
- *Compared:* no `==`, so none for a record holding one. `Secret.sameAs`
  compares on the host without stopping at the first difference
  (service-crypto.md §1.2).
- *JSON:* see question 2. With the instance above, `@[json] type Login =
  { user: Text, password: Secret }` reads a password from a body, and
  writing it gives `"password":"***"` **[run]**.
- *Read:* `secret.reveal`. One name, so a review searches for it.

What the language can't give: a secret can still be copied into a `Text`
by `reveal` and then printed; nothing wipes memory, as `secrecy` does on
drop; and a password that an author types as `Text` is not a secret to
the compiler (D4182's question, on the backlog).

**Std's own leaks, same lane [proposal].** A printed `Http.Request` shows
`headers = { entries = [authorization: Bearer abc123] }` **[run]**.
`Http.Headers` writes its own `Show`, so it can mask the values of
`authorization`, `proxy-authorization`, `cookie` and `set-cookie`. A
request's body is bytes and prints as numbers; leave it.

## 4. What is said to whom

**Proposal**, as rules the std documentation states and the code keeps:

| Audience | May be told | Never |
|---|---|---|
| A client, 4xx | where in *its own* input (`wanted`), words the author wrote, values quoted from that input, a rule's name | anything from another request or the database; a `Secret` (it can't be quoted: no `Show` with content) |
| A client, 5xx | `{"code":"internal","message":"something went wrong"}` and nothing else. Already so: "a 500 never shows its reason" **[read: Http.sw, and its test]** | the reason |
| The log | the reason for a 500, the route, a rule's name, timings | a `Secret`; a masked header's value. Log fields are JSON (request-pipeline.md §4), so a record reaches a log only if marked, and a secret in it is written `"***"` |
| A failed test | everything `Show` gives | a `Secret`, which prints as its mask |

OWASP's logging guidance lists what "should usually not be recorded
directly in the logs", passwords, access tokens and encryption keys among
them; CWE-532 is the weakness's name **[web: cheatsheetseries.owasp.org
Logging Cheat Sheet; cwe.mitre.org 532]**. GitHub in 2018 told users that
"a recently introduced bug exposed a small number of users' passwords" to
its internal logs **[web: quoted by bitdefender.com]**.

One caution on rule 1. Quoting the value back is right for a weight and
wrong for a password: Jakarta's `${validatedValue}` would echo it. Here
the type decides: a `Secret` field has no text to quote.

## 5. Questions that are Matt's

**1. How does an author give a rule its words?** *Recommend: an attribute
on the proof field, one rule a field (A with D).* The problem: a client is
sent `finish.value ≤ 1440`. The change: `@[says "…"]` beside each proof
field, with the record's fields quoted by `${…}`; the field's name goes
with the refusal as a code. What it does: the words sit beside the rule
they explain and can't blame the wrong one.

```
-- recommended
@[says "a booking ends by midnight, and ${finish} is past 1440"] sameDay: finish.value ≤ 1440

-- the other way: a function the type owns
ok: start.value < finish.value ∧ finish.value ≤ 1440
def Span.refusal (start finish: SafeNat): Text :=
  if finish.value ≤ start.value then "a booking must end after it starts" else "a booking ends by midnight"
```

The function can say more, and it can also be wrong about which condition
failed. About 3 to 4 lane-hours for the attribute, the `rule` in the
refusal and the hint **[guess]**. The attribute's name is part of the
question; `says` is a suggestion.

**2. May a secret be read from JSON, with a writer that masks?**
*Recommend: yes.* The problem: a sign-in body carries a password, so
`Secret` must be readable from JSON, and `Json.Codec` is one interface
for both directions. The change: `Secret`'s codec reads text and writes
`"***"`. What it does: `Login` can be marked and can never send its
password back. Its price: writing no longer undoes reading for `Secret`,
so when the round-trip law arrives (deriving-from-shape.md stage 4),
`Secret` is its one named exception, or the interface splits into a
reader and a writer then.

```
-- recommended
@[json]
type Login = { user: Text, password: Secret }
-- handler: Password.check stored login.password

-- the other way: Secret has no JSON form at all
@[json]
type Login = { user: Text, password: Text }        -- prints, and is written back, in full
-- handler: Password.check stored (Secret.of login.password)
```

With "no", every body that carries a secret holds it as `Text` first,
which is the leak the type was for.

Not asked: whether only marked types should print (D4182, on the
backlog); the mask's spelling; masking std's headers. Those are small or
already answered.

## 6. Stages, findings and what wasn't verified

| Stage | What | Size **[guess]** |
|---|---|---|
| 1 | `Std.Secret` as in §3, masked headers, a guide section, SW-7657 closed as answered by `abstract type` | 1 to 2 lane-hours |
| 2 | `@[says]`, `rule` in `Described.Refusal` and in a 400's `details`, the hint | 3 to 4 |
| 3 | `Hole.of T`; a reader that gathers every refusal, for forms and settings | 3 to 5 |

Findings worth tickets:

- Reading stops at the first failed proof field; forms and settings want
  all of them (§2).
- `Http.Headers` prints `authorization` and `cookie` values **[run]**.
- A lint for the pattern `type X = new Text` with a hand-written `Show`
  that hides the value could suggest `abstract`, since `.value` is still
  public there (request-pipeline.md's first `Secret` was exactly this).

Not verified: that an attribute's text can be pasted into the generated
reader with the fields in scope was read from how the reader is
generated, not tried; the `Wire` line of refused.sw.txt was run with a
`Nat` port (which adds a second, unrelated error); the survey's
quotations came through a summarising fetch; nothing here measures what a
masked `Show` costs.

## 7. As built, stage 1 (23 December 2026)

`Std.Secret` (`crates/elab/src/std/Secret/Secret.sw`): `of`, `reveal`,
`fromEnv`, a `Show` of `***`; no `==`, no codec (question 2 is open), and
no `sameAs`, since a comparison in constant time needs the host. A printed
`Http.Header` masks the four headers that sign a caller in. The guide's
chapter 6 has "A type that is never shown".

One thing the note got wrong. A failed `==` in a test does not print
through `Show`: it prints both values' structure, so two requests that
differ only in `authorization` are shown with the header's real value and
the position of the first difference **[run]**. That is right for the
test's author and means the mask holds for `${…}` only. A `Secret` is not
reached this way in practice, because it has no `==` and a record holding
one gets none.
