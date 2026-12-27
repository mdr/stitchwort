# Other people's JSON: how it is written, and how a type says so (SW-8610)

26 December 2026. A survey of thirteen published JSON APIs and formats, of how eight libraries let a type say its JSON form, and a small set of annotations for `@[json]`. Nothing here is built. The five programs in [json-mapping/](json-mapping/) run with batch 73's compiler and library; where they need something that doesn't exist yet they do it by hand and say `WANTED`. It takes over `untidy.sw` and D4242 from [typed-http-client.md](typed-http-client.md). Matt's direction (26 December) is the starting point: plain text by default for a type of words (being built, SW-8607), and "a few ways that we can support a mapping".

## The page that stands alone

**What is out there.** Thirteen sources, from Stripe and GitHub to a bank standard and JSON-RPC. Most of the ways they differ from a tidy Stitchwort type are few and regular:

- *Names.* Six of thirteen write every key in `snake_case`, two in `PascalCase`. Fixed lists of words come in lower case, in capitals, or as numbers, sometimes two ways in one answer (GitHub).
- *Lists of words that grow.* GitHub calls adding a word to a list a change that breaks nobody. A reader that knows four words and meets a fifth must not fail the whole answer.
- *Times and numbers.* Times are text (four sources) or a count of seconds (three). Big numbers and money often come in quotes (five); Stripe's money is a plain count of pence.
- *Wrappers.* Almost every list comes inside an object (`data`, `has_more`). These need no annotation at all: a type with a parameter does it today.

**How others say it.** Every library surveyed has a rename for one field, most have a naming style for a whole type, and all have a way out to hand-written code. The bugs and warnings cluster in four places: unions told apart by shape, "flattening" one object into another, a naming style set for a whole program (Kotlin's own documentation warns against it), and the many meanings of missing, `null` and default. Only two can keep going on an unknown word, and both throw the word away.

**What suits us.** Four additions, each small, each said on the type, none for a whole program:

```
@[json, json.names "snake_case"]           -- every key and word below, said once
type Intent = {
  id: Text,
  amount: SafeNat,                          -- 2000, a count of pence
  @[json.as Json.seconds] created: Instant, -- 1680800504
  @[json.either] retries: SafeNat,          -- 3 or "3"
  status: Status,
  paymentMethodTypes: List Text             -- "payment_method_types"
}

@[json, json.names "snake_case"]
type Status =
  | RequiresPaymentMethod                   -- "requires_payment_method"
  | Succeeded                               -- "succeeded"
  | @[json.other] Other (word: Text)        -- any word we don't know, kept
```

What should *not* get an annotation matters as much. Wrappers, an id that sometimes comes as the whole object, and Slack's `ok` beside the answer all work today with ordinary types, and that is where they should stay:

```
@[json]
type Page (item: Type) = { data: List item, @[json.name "has_more"] hasMore: Bool }

@[json]
type Charge (customer: Type) = { id: Text, customer: customer }
-- Page (Charge Text) where the id comes; Page (Charge Customer) where the call asked for the customer
```

Nor should unions told apart by shape, flattening, or any setting for a whole program: those are where the other libraries' bug reports are.

**Reading back what was written** stays a theorem for names (they are only different strings). For the other three it holds with a condition that is easy to say: the kept word isn't one of the known ones; the time is a whole second. Dates in text already have such a condition today (the years 1 to 9999).

**Order to build**, smallest useful first (agent time, guesses from the database library's stages): names for a whole type (35 min); the kept unknown word (40 min); `json.as` with seconds and milliseconds (45 min); a number quoted or not (20 min); a decimal type, since std has none (45 min). After those, the Stripe, GitHub and Open Banking answers in §4 need no codec by hand.

Three questions for Matt are in §5: the naming style, the kept unknown word, and whether field forms are one general annotation (`json.as` with library values) or a named one each.

---

## 1. What is out there

Thirteen sources, read from their published pages on 26 December 2026 (§7). Most pages came through a summarising reader, so quotes are short; "n.v." is not verified on a fetched page. Not reached, though the brief named them: Twitter v1.1, Elasticsearch, GeoJSON, FHIR, Shopify. Thirteen hand-picked sources are an indication, not a statistic, and four of them are formats that many APIs follow (Google's protobuf JSON, JSON:API, GraphQL, JSON-RPC) rather than single APIs.

| Source | Keys | Words of fixed lists | Unions | Missing and `null` | Numbers, money, time | Wrapper |
|---|---|---|---|---|---|---|
| Stripe | snake | lower snake | `type` plus a sub-object named after it; `object` beside every object | sends `null` widely | money a whole number of the smallest unit; time unix seconds; ids text | `{object:"list", data, has_more}`, cursor |
| GitHub REST | snake | lower (`state_reason`) and CAPITALS (`author_association`) in one object | a label is "string or object" | sends `null`; in a PATCH `null` clears | ids numbers (int64); time RFC 3339 text | none; pages by `page`, `per_page` |
| Slack | snake | lower snake error words | `type` beside the fields | `null` in a request means the default | `ts` is text, `"1483037603.017503"`, "actually message IDs" | `ok` beside the answer; `{ok:false, error}` |
| Discord | snake, `_errors` | number codes; CAPITALS in validation | n.v. | marks optional and nullable separately | ids text ("always returned as strings"); ISO 8601 | n.v. |
| Google protobuf JSON | camel, `@type` | CAPITALS | `@type` beside; a `oneof` is whichever key is present | writers leave out; `null` reads as unset | int64 text, int32 number; RFC 3339; duration `"1.000340012s"`; bytes base64 | (a format) |
| AWS DynamoDB | type letters `S`, `N` | | the tag is the wrapping key: `{"S":"Joe"}` | `{"NULL": true}` | numbers text: `{"N":"35"}` | n.v. |
| OpenWeatherMap | snake, `"1h"` | number codes beside a word | none | leaves out what "just not happened" | time unix seconds; readings are floats | none |
| UK Open Banking 3.1.11 | Pascal | Pascal (`Credit`, `InterimAvailable`), dotted error codes | n.v. | optional "must be excluded"; an empty list must be sent | money decimal text `"165.88"` with `Currency`; RFC 3339 with offset | `Data`, `Links`, `Meta` |
| JSON:API | any; may start `@` | n.v. | `type` beside `attributes` | `null` and `[]` and missing all differ | `id` "MUST be strings" | `data` or `errors`, `included`, `links` |
| GraphQL answers | | n.v. | n.v. | a failed field is `null` | | `data`, `errors`, `extensions` |
| JSON-RPC 2.0 (the old one) | lower | number error codes | `result` or `error`, whichever is present | no `id` and `id: null` differ | `id` text, number or null | `jsonrpc`, `result`/`error`, `id` |
| Kubernetes | camel | CAPITALS (`ADDED`), Pascal (`kind`) | `kind` beside the fields | left out means unknown | `resourceVersion` text | `kind`, `metadata.continue`, `items` |
| Telegram Bot API | snake | lower | `type` beside (MessageOrigin); none (Update: "at most one of the optional fields") | leaves out | ids numbers "at most 52 significant bits"; unix time | `ok`, `result` or `description` |

**The count** (verified sightings only), and whether it matters to us:

| Shape | Of 13 | Matters? |
|---|---|---|
| Keys in another style than ours: snake 6, Pascal or capitals 2 (camel, ours, 2) | 8 | **Yes, most of all**: every multi-word key |
| A key that is no name (`1h`, `@type`, `_errors`) | 4 | Works today: `@[json.name "1h"]` (run) |
| Words lower or lower snake 4; CAPITALS 4; Pascal 2; mixed in one API 3 | 10 | **Yes**: with the style of §3.2 |
| Words as numbers (mostly error codes) | 4 | No annotation: an error code is a number |
| A list of words said to grow (GitHub: "Adding enum values" breaks nobody); none says "tolerate unknown words" | 1 said, more in fact | **Yes**: Stripe lists about a hundred payment methods |
| Tag beside the fields | 6 | Works today (`@[json.tag "type"]`) |
| Tag as the wrapping key, or the case is the key present | 4 | Later (§3.3) |
| Tag plus a sub-object named after it (Stripe) | 1 | No annotation |
| Told apart by shape only (string or object) | 3 | No annotation, by design |
| Sends `null` 3; leaves out 5; the two differ 4; said to be the same 2 | | Works today (`Option`, a default, `Json.Patch`), with one gap: `null` for a field with a default |
| A whole number or id as text | 5 | Works today (`@[json.text]`); quoted *or not* is D4242 |
| Money: whole smallest units 1, decimal text 1, float 0 | 2 | A decimal type is missing in std |
| Time: RFC 3339 text 4, unix seconds 3, other text (duration, `ts`) 2 | 9 | Text works today; **seconds wanted** |
| An id or the whole object | 2 | Works today, with a type parameter (run) |
| One thing or a list by count | 0 (two by request, not by count) | No |
| A map with free keys (`metadata`, `meta`, `extensions`) | 6 | Works today (`Map Text …`, `Json`) |
| Unknown fields: ignore said or implied 3; refuse 2 (protobuf by default) | | Works today: skipped |
| A list in a wrapper with paging 5; `ok` 2; `data`/`errors` 4; none 1 | 11 | Works today with ordinary types (run) |
| An inner thing's fields spread into the outer | 0 | No |

So the common ones are names, words and their growth, seconds, numbers in quotes, and wrappers. Wrappers and most of the rest already work. The rare ones (one-or-many, flattening, an id as both number and text) didn't appear at all in what was verified.

## 2. How others say it

Checked against each library's documentation or source on 26 December 2026 (§7). Unison's JSON library could not be re-read here; [typed-http-client.md](typed-http-client.md) §1.1 read it the same day: decoders written by hand, nothing written from the type.

| | serde (Rust) | circe (Scala 3) | jsoniter-scala | aeson (Haskell) | Lean 4 | kotlinx | Go v1 |
|---|---|---|---|---|---|---|---|
| One field's name | `rename`, `alias` | none | `@named` | none | none | `@SerialName`, `@JsonNames` | `json:"name"` |
| All fields' names | `rename_all`, 8 styles | `withSnakeCaseMemberNames` … | `withFieldNameMapper` | `fieldLabelModifier` | none | `namingStrategy` | none |
| Words | `rename`, `rename_all` | `with…ConstructorNames` | name mappers | `constructorTagModifier`, `allNullaryToStringTag` | the constructor's name | n.v. | none |
| Union tag | wrapping key (default), `tag`, `tag`+`content`, `untagged` | wrapping key (default), `withDiscriminator` | `type` beside (default) | `{tag, contents}` (default), three more | wrapping key, fixed | `type` beside (default) | none |
| Missing, `null`, default | `default`, `skip_serializing_if` | `withDefaults` | nine switches | `omitNothingFields`, `allowOmittedFields` | a `?` on the field's name | `encodeDefaults`, `explicitNulls`, `coerceInputValues` | `omitempty`, `omitzero` |
| Unknown fields | ignored; `deny_unknown_fields` | `withStrictDecoding` | skipped; a switch | `rejectUnknownFields` | none | **refused**; `ignoreUnknownKeys` | ignored; `DisallowUnknownFields` |
| Unknown word | `other`, on a case with no fields | none | none | none | none | `coerceInputValues`: becomes the default | none |
| Number in quotes | none (`serde_with`) | none | `@stringified`, `withAllowStringifiedNumbers` | none | fixed by type (`UInt64`) | `isLenient`, for everything | `,string` |
| Dates | none (`serde_with` `TimestampSeconds`) | none | ISO 8601 only | none | none | none seen | none |
| Flattening | `flatten` | none | none | none | parent structures | none | embedded structs |
| Way out | `with`, `from`/`into` | by hand | by hand | by hand | by hand | `KSerializer` | `MarshalJSON` |

**What people complain of**, and what each tells us:

1. *Unions told apart by shape.* serde #773, "Better message when failing to match any variant of an untagged enum" ("This message could be a lot better"); aeson's own documentation of `UntaggedValue`: "Only the last error is kept when decoding", and "If some encodings overlap, the first one defined will succeed"; circe: "the constructors will be tried in alphabetical order". **Never write these from the type.**
2. *Flattening.* serde's documentation: `deny_unknown_fields` "is not supported in combination with flatten"; #1183 (open), "Internal buffering disrupts format-specific deserialization features"; #1393, #1682 (titles by search). **No flattening.**
3. *A naming style for a whole program.* kotlinx's documentation: the style "is applied to all properties regardless of whether their serial name was taken from the property name or provided by [SerialName] annotation ... one cannot avoid transformation by explicitly specifying the serial name"; a collision "will lead to a deserialization exception"; "Global naming strategies are very implicit: by looking only at the definition of the class, it is impossible to determine which names it will have in the serialized form". Go's v2 discussion lists v1's case-insensitive matching of keys as a fault. **The style goes on the type; a name written out wins and is left alone; a clash is a compile error; nothing ignores case.**
4. *Missing, `null`, default.* serde #1042 (the "double option"); aeson #1084, #687, #306 (titles by search); Lean's own comment that `Option (Option α)` isn't read back; jsoniter's two switches for nested options; Go: "A nil Go slice is marshaled as a JSON null". **Ours is already written down case by case (`docs/syntax.md`, and `Json.Patch`); change it as little as possible.**
5. *The tag's key.* aeson: a field named like the tag, and "the tag gets overwritten by the encoded value of that field!"; circe's documentation says a tag beside the fields "isn't the default behavior since it has some weird corner cases"; kotlinx writes the tag or not by the static type. **Ours is `E-MARK-NAME-CLASH` already.**
6. *The unknown word thrown away.* serde's `other` is "Only allowed on a unit variant"; kotlinx turns the word into the field's default. Neither can log the word or send it back. **Keep the text.**
7. *Options outside the type.* circe's `Configuration`, kotlinx's `Json { … }`, aeson's `Options`, Go's `Decoder` settings ("cannot be used with the `Marshal` and `Unmarshal` functions"): the same type has a different JSON at different call sites. **A type has one JSON form, which is what makes "reads back what it wrote" a statement about the type.**

What nearly all have: a rename, a style for a whole type, a choice of where the tag goes, a way out. What few have: a kept unknown case (nobody, with its text), numbers in quotes (two), dates (one), limits against hostile input (jsoniter only; ours are in the reader already).

## 3. What would suit us

### 3.1 Four ways to say it

| Way | Is | Good for | Costs |
|---|---|---|---|
| **A mark** on the type, a field or a case | `@[json.name "has_more"]` | a difference in *spelling*: names, words, how a number or a time is written | each is language to learn; combinations must be thought through |
| **A codec as a value**, for one type | `instance Role.json: Json.Codec Role := Role.spelling.json`; `Json.Codec.via`, `Json.Codec.formatted` | a leaf written oddly, once | today it needs a type of its own, so the outside spelling leaks into the program's types (`created: Created`, then `.at` everywhere: [stripe.sw](json-mapping/stripe.sw)); through `Json` the description is lost (`amount: Json` in the outline, run: [either.sw](json-mapping/either.sw)) |
| **A second plain type** of the outside shape, and a function | `@[json] type UpdateWire = { message: Option Message, poll: Option Poll, … }` and `UpdateWire.toUpdate` | a difference in *structure*: Telegram's update, Stripe's `type` plus sub-object, anything flattened | two types; but each is honest, the function is tested or proved like any other, and the outside type documents the API |
| **A setting for a whole type or program** | aeson's `Options`, kotlinx's `Json { }` | nothing a mark on the type doesn't do | §2, complaints 3 and 7 |

Recommended: marks for spelling, kept few; a second type and a function for structure; codec values as the way out, made usable *at the field* (below) so they stop leaking; no settings.

### 3.2 The set

Each with the type, the JSON, the law (`Json.IsFaithful`, that what is written is read back), the OpenAPI document, the error, and how it sits with the others.

**(a) Words as plain text.** Being built (SW-8607). The word is the case's name as it is written: `type Status = | Paid | Open` is `"Paid"`; with `@[json.name "paid"]`, `"paid"`.

**(b) A style for a whole type: `@[json.names "snake_case"]`.** Question 1.

```
@[json, json.names "snake_case"]
type Issue = { stateReason: Option Reason, createdAt: Instant, @[json.name "html_url"] page: Text }
-- {"state_reason":"completed","created_at":"2011-04-22T13:33:48Z","html_url":"…"}

@[json, json.names "SCREAMING_SNAKE_CASE"]
type Association = | FirstTimeContributor | Member | None_
-- "FIRST_TIME_CONTRIBUTOR"
```

- Five styles, each written in itself: `"snake_case"`, `"camelCase"`, `"PascalCase"`, `"SCREAMING_SNAKE_CASE"`, `"kebab-case"`. This is Matt's "render it as all caps".
- It applies to every name the type declares: its fields' keys and its cases' words or tags. A `@[json.name]` wins and is written exactly as given (kotlinx's trap). The tag's key (`@[json.tag "type"]`) is as written.
- One rule for where words split, said in the documentation in a sentence: a new word starts at each capital letter; a run of capitals is one word (`userID` is `user_id`, `HTTPServer` is `http_server`); digits stay with the word before them (`last4`, `line1`, which is how Stripe writes them).
- On the type only. Not for a file, a namespace or a program.
- *Law:* unchanged. The names are worked out when the type is checked and are ordinary strings in its description, exactly as `@[json.name]`'s are; two that come out the same are `E-MARK-NAME-CLASH`, as today.
- *OpenAPI:* the properties under their JSON names, as `@[json.name]` gives today. *Errors:* paths already use the JSON's keys (`Data.Balance[0].Amount.Amount`, run). *Seeing the names:* `Json.outline`, and hover on the field.
- What it saves: 5 of 11 fields in [github.sw](json-mapping/github.sw), and every field in [openbanking.sw](json-mapping/openbanking.sw).

**(c) A case for words we don't know: `@[json.other]`.** D4242's first. Question 2.

```
@[json, json.names "snake_case"]
type Reason = | Completed | Reopened | NotPlanned | Duplicate | @[json.other] Other (word: Text)
-- "completed" reads Completed; "transferred" reads Other "transferred", and is written "transferred"

@[json, json.tag "type"]
type Source = | @[json.name "card"] Card (last4: Text) | @[json.other] Other (tag: Text)
-- {"type":"wallet","email":"…"} reads Other "wallet"; written {"type":"wallet"}
```

- On one case, which has exactly one field, a `Text`. In a type of words it takes any text that isn't a known word. In a union with a tag it takes any object whose tag isn't known, keeps the tag and drops the fields. Whether a second field of type `Json` should keep the whole object: not in the first version; nobody surveyed has it, and a program that must pass objects through unread can hold a `Json`.
- Without it nothing changes: an unknown word is refused with the list, as today (`data[0].status: expected "requires_payment_method", … or "succeeded", found "requires_review"`, run). So our own services, whose lists are closed, don't get it by accident.
- *Law:* `Other "completed"` is written `"completed"` and read back as `Completed`. So the law holds for every value except an `Other` holding a known word (§3.4). By hand today it is eight lines a type ([github.sw](json-mapping/github.sw), `ReasonOr`), with the same hole and no theorem at all.
- *OpenAPI:* a string, with the known words given as examples; `enum` would promise a closed list. *Error:* none for an unknown word, which is the point; a number there is still `expected text`.
- *With the others:* the known words follow the type's style; the kept text is never changed. Such a type has no `Spelling` (it isn't finite). The mark makes it a map's key (built since), and it is a column and a query parameter by a `Spelling.Open` (SW-8717, below).
- *As a column (SW-8717, 26 December 2026; built).* A column wants a proof that every value reads back, and `Other "pending"` is written `pending` and read as `Pending`. Weighed:

  | | What the user writes | What is proved | `Other "pending"` |
  |---|---|---|---|
  | (a) The column refuses that one value | nothing for it | every value reads back from what the column has for it, with no condition; every value read from a text fits | `CantHold`, before anything is sent, as a number over `bigint` is; a condition on it finds nothing, in the model and on the server |
  | (b) The value is put right as it is made: a proof in `Other` | a second field, and a proof or an `if` at every place that makes one; `@[json.other]` would have to allow the field (a change of the mark) | that there is no such value | can't be written |
  | (b') The value is put right by the column: `Other "pending"` stored as `pending` | nothing | reading back only with a condition, so `Sql.Stored`'s law would be weaker for every type | quietly another value |
  | (c) An open spelling beside `Spelling` | `def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases`, then a line for each use, as with `Spelling` | that every text is read, and is the word of what is read | as each use says |

  Taken: (c), with (a) for its column. The column's text for `Other "pending"` is the word with U+0000 before it: a text of its own, so the law holds as it stands, and one that no database can hold, so the write is refused by the rule that was there and every condition means the same on both sides. Nothing in `Sql` changes, and no new text is ever sent. An address and JSON have no way to refuse, and write the word, which is what anybody else would read it as; `Status.spelling.read` never gives such a value. The words are taken from the mark and not written again. No new mark: one that gave the column too (`@[json, sql]` on a union, say) would save two lines and is Matt's to want.

**(d) A codec at the field: `@[json.as VALUE]`.** Question 3.

```
@[json.as Json.seconds] created: Instant              -- 1680800504
@[json.as Json.millis] updated: Option Instant        -- 1680800504000, or left out
@[json.as Json.decimalText] amount: Decimal           -- "165.88"
```

- `@[json.text]` and `@[json.digits]` are already this underneath: a table in the compiler from the mark and the number's type to a codec value in std (`("json.text", "Nat", "Std.Json.text")`, `crates/elab/src/marks.rs`). `json.as` lets the field name the value, so a new form is a library value with its law, not a compiler change. [declaring-marks.md](declaring-marks.md) §1 already drew a database's mark this way (`@[row.as Sql.Row.bigint]`).
- The value is a `Json.Codec T` for a type `T` in the field's type, and stands in for `T`'s own codec wherever `T` occurs in that field (`Option Instant`, `List Instant`), which is `json.text`'s rule. No `T` in the field: `E-MARK-FIELD`.
- First values in std: `Json.seconds` and `Json.millis` for `Instant` (the ticket's "dates as seconds"). Stripe, OpenWeatherMap and Telegram write seconds; milliseconds weren't in the survey but are what JavaScript's clock gives, so both.
- *Law:* each value brings its own. `Instant` counts microseconds, so seconds are read back for an instant on a whole second, and milliseconds for one on a whole millisecond (§3.4). The codec written by hand in [stripe.sw](json-mapping/stripe.sw) has the same condition and no theorem.
- *OpenAPI:* `type: integer, format: unixtime` (a registered format: "seconds since Jan 1st 1970"). `Described.Shape` has a named form only for text (`SFormatted`); a number needs one too.
- *Error:* `created: expected a whole number of seconds, found "2026-12-24T14:08:01Z"`. A finding on the way: today a time's codec says `closed_at: expected text, found 1303479228` (run); it should say `expected a moment such as …`.
- *A value of your own* is where the hand-written codecs of [either.sw](json-mapping/either.sw) would go, staying off the program's types. How the type's `Json.IsFaithful` then takes the value's law: not tried (§6).

**(e) A number quoted or not: `@[json.either]`.** D4242's second. Asked with question 3.

```
@[json.either] retries: SafeNat               -- reads 3 and "3"; writes 3
@[json.text, json.either] id: Nat             -- reads 9007199254740993 and "9007199254740993"; writes the text
```

- It changes reading only. What is written is what the field would write without it, so a plain `Nat` still says `json.text` or `json.digits` (D4176 stands).
- Why a mark and not everybody's reading: every library that has this makes it a choice (`,string`, `@stringified`, `isLenient`), and a service of ours that takes `"12"` for a count would say so in its OpenAPI document or lie. Google's format is the model case: it writes int64 as text, and its readers take both.
- A named mark, not a `json.as` value, because it covers four number types and two ways of writing; as rows in the existing table that is one name.
- *Law:* unchanged, since reading still reads what is written; one lemma each in std. *OpenAPI:* for a request, `oneOf` an integer and a string of digits; for an answer, what is written. *Error:* `retries: expected a whole number, in quotes or not, found "12.50"` (the hand version's, run).

**(f) A decimal type, not an annotation.** std has no decimal and no money (a search of std: only `Rat`, and `Json.Number`, which is digits and a power of ten). Open Banking writes `"165.88"` with the pattern `^\d{1,13}$|^\d{1,13}\.\d{1,5}$`; DynamoDB writes every number as text.

```
type Decimal = { digits: Int, places: Nat }       -- 165.88 is { digits = 16588, places = 2 }
@[json.text] amount: Decimal                      -- "165.88"
@[json.digits] rate: Decimal                      -- 0.25
```

- Like a plain `Nat`, a `Decimal` in a marked type says how it is written, and for the same reason: a reader with floats rounds it. The two existing marks do it; `json.either` goes with them.
- `1230.00` and `1230` are different values, as `Json.Number`'s are, so that what is read is written back as it came. *Law:* without a condition. *OpenAPI:* `type: string, format: decimal` (registered). Money stays a program's own record of a `Decimal` and a currency ([openbanking.sw](json-mapping/openbanking.sw), `Money`); Stripe's whole pence are a `SafeNat` today.

**(g) `null` where a field has a default.** No annotation: a small change to reading. Today `{"title":"a","labels":null}` into `labels: List Text := []` is `labels: expected a list, found null` (run: [shapes.sw](json-mapping/shapes.sw)). Go writes an empty list as `null` unless told otherwise, and Google's format says "`null` is valid for any field and leaves the field unset". Recommend: for a field with a default whose type isn't an `Option`, `null` reads as the default. The law is untouched (we never write `null` there). It does make our own services take `null` in such fields, which belongs with D4236's question of how strict a service's requests are; I would do it for everybody.

### 3.3 What should not have an annotation

- **Wrappers and paging.** `type Page (item: Type) = { data: List item, hasMore: Bool }`; JSON:API's and GraphQL's `data` and `errors` likewise. Run today.
- **A wrapper beside the answer** (Slack's and Telegram's `ok`): read the object twice, once as `{ ok, error }` and once as the answer, since keys a type doesn't have are skipped. 8 lines, run today, and it belongs in the client library once, not on every type.
- **An id or the whole object** (Stripe's `expand`): the caller asked for it, so the caller knows which: `Charge Text` or `Charge Customer`. Run today. Where an API really sends either unasked, a codec by hand through `json.as`.
- **Flattening.** Not in the survey, and serde's worst corner. Reading twice does the reading; for writing, a second type.
- **Unions told apart by shape** (GitHub's label, "string or object"). By hand, where the order tried and the error are the author's to say. A library function for "the first of these that reads" would help and needs a shape for "any of"; later.
- **The tag as a wrapping key** (`{"S":"Joe"}`; four of thirteen, and the default in serde, circe and Lean). The one structural form common enough that it may earn a mark (`@[json.tag.around]`, say), but it has two sub-forms (the value is the case's fields as an object, or its one field bare) and deserves its own half page when a real API needs it. Until then: a record of optional fields, which is how Telegram describes its own update ("At most one of the optional fields can be present"), and a function to the union.
- **Stripe's `type` plus a sub-object named after it.** One source. A record with `type: Text` and optional fields.
- **Words as numbers.** Mostly error codes, which are numbers. A `Spelling` over numbers if it is ever asked for.
- **A second name accepted when reading** (serde's `alias`), **matching that ignores case**, **an empty string for nothing**, **one thing or a list**: none seen in the survey.
- **Keeping unknown fields**, or refusing them: the first is a `Json` field's job; the second is D4236.
- **Any setting for a file, a namespace or a program.**

### 3.4 Reading back, and the condition it now needs

`Json.IsFaithful T` asks that *every* value is read back. That is already too much for any type holding a time: `docs/syntax.md` says a type that holds an `Instant` or a `Date` "isn't `Json.IsFaithful`", because only the years 1 to 9999 have a text, and `Json.decodeEncodeInstant` proves the read-back for those. The outside mappings add two conditions of the same kind:

| Mapping | Read back when |
|---|---|
| names, words, `json.either`, `Decimal`, `null` as the default | always |
| a time as text (today) | the year is 1 to 9999 (`Instant.inTextRange`) |
| `Json.seconds`, `Json.millis` | the instant is on a whole second, or millisecond |
| `@[json.other]` | the kept text isn't one of the type's words |

Recommend one law with the condition as part of it, in place of a theorem per case: for a type and a property of its values, every value with the property is read back; `Json.IsFaithful` is that with the property "always". A marked type's property is the conjunction of its fields', which is decidable for all four rows. This is the sentence SW-8607's ticket asks for ("the unknown tag isn't one of the known"), and it would give types with dates a law for the first time. It needs a pilot before a design (as SW-7806 was for `IsFaithful`): about 45 minutes, not tried here. The alternative for `Other`, a proof field in the case (`Other (word: Text) (new: …)`, checked on reading as proof fields are today), makes the law unconditional but asks every program that builds an `Other` for a proof; not recommended as the default.

*The pilot (SW-8619, 26 December): it works, and isn't worth adding until a program needs it; a proof field in the type does the job today. [json-read-back.md](json-read-back.md).*

The other direction, that an outside answer read and written again is the same JSON, is false on purpose and shouldn't be stated: unknown keys are dropped, `null` and missing meet, and `+00:00` comes back as `Z` (run: [openbanking.sw](json-mapping/openbanking.sw)).

### 3.5 The order to build

Agent time; guesses, scaled from the database library's stages (13 to 60 minutes each).

| | What | About | Needs |
|---|---|---|---|
| 0 | words as plain text (SW-8607) | in progress | |
| 1 | `@[json.names]`, five styles, with the guide and `docs/syntax.md` | 35 min | question 1 |
| 2 | `@[json.other]` for words and for tagged unions, with its read-back theorem stated with the condition | 40 min | question 2 |
| 3 | `@[json.as]`; `Json.seconds`, `Json.millis`; a number shape with a format; the better message for a time | 45 min | question 3 |
| 4 | `@[json.either]` | 20 min | question 3 |
| 5 | `Decimal`, with `json.text` and `json.digits` | 45 min | |
| 6 | `null` reads as a field's default | 15 min | the orchestrator's call, or with D4236 |
| 7 | pilot: the law with a condition (§3.4) | 45 min | |
| later | the tag as a wrapping key; "the first of these that reads" | when an API needs one | |

1 and 2 touch the same table in the compiler and should run one after the other; 5 is independent. After 1 to 5 the three answers below need no codec by hand.

## 4. Three real answers, end to end

Each file runs today (`stitchwort run`, batch 73). The JSON is the published example where the page gave one (Stripe), and otherwise assembled from the fields and values the page lists.

**Stripe, a page of payment intents** ([stripe.sw](json-mapping/stripe.sw)). Today: 36 lines of types and codecs, of which 14 are by hand (the seven words, and a type of its own for the time).

```
today                                                with 1 to 3
type Status = | RequiresPaymentMethod | …            @[json, json.names "snake_case"]
def Status.spelling: Spelling Status := …7 arms      type Status = | RequiresPaymentMethod | … | Succeeded
instance Status.json: Json.Codec Status := …           | @[json.other] Other (word: Text)
type Created = { at: Instant }
instance Created.json: Json.Codec Created := …       @[json, json.names "snake_case"]
@[json]                                              type Intent = {
type Intent = {                                        id: Text, amount: SafeNat, currency: Text,
  id: Text, amount: SafeNat, currency: Text,           @[json.as Json.seconds] created: Instant,
  created: Created,                                    customer: Option Text,
  customer: Option Text,                               status: Status,
  status: Status,                                      metadata: Map Text Text,
  metadata: Map Text Text,                             paymentMethodTypes: List Text
  @[json.name "payment_method_types"] …              }
}
```

Run today: the published example reads and is written back; a status we don't list fails the page, `data[0].status: expected "requires_payment_method", "requires_confirmation", "requires_action", "processing", "requires_capture", "canceled" or "succeeded", found "requires_review"` (with `json.other`: read); a customer sent whole into `Option Text` says `data[0].customer: expected text, found {"id":"cus_NffrFeUfNV2Hib","object":"cus…`, and `Intent`'s customer as a parameter reads either ([shapes.sw](json-mapping/shapes.sw)).

**GitHub, an issue** ([github.sw](json-mapping/github.sw)). Today: five `@[json.name]`s on eleven fields, and eight lines by hand so that a reason we don't know (`"transferred"`, invented; the documented four are `completed`, `reopened`, `not_planned`, `duplicate`) is kept. Run: read, and written back with the unknown reason intact. With 1 and 2: no names, no codec; `author_association` becomes a type with `"SCREAMING_SNAKE_CASE"` instead of a `Text`. Not covered by anything proposed, on purpose: a label that is "string or object".

**UK Open Banking, an account's balances** ([openbanking.sw](json-mapping/openbanking.sw)). Today: a `@[json.name]` on every one of eleven fields, and a decimal by hand that keeps the number as written. Run: read, and written back, the time's `+00:00` as `Z`; an amount without quotes is `Data.Balance[0].Amount.Amount: expected text, found 1230.00`; `"12,30"` is refused. With 1 and 5: `@[json.names "PascalCase"]` on five types and `@[json.text] amount: Decimal`. `Credit` and `Debit` are right as they stand once SW-8607 lands.

OpenWeatherMap would be the fourth, and can't be done today for another reason: its readings are floats (`"1h": 3.16`), and there is no `Json.Codec Float`. That is D4176's neighbour and a question of its own.

## 5. Questions for Matt

**Q1. A naming style for a whole type?**
*Problem:* eight of thirteen sources write keys in a style that isn't ours, so a type for one of them carries `@[json.name "created_at"]` on nearly every field: 5 of 11 for a GitHub issue, 11 of 11 for a bank balance. Words have the same trouble (`"requires_payment_method"`, `"FIRST_TIME_CONTRIBUTOR"`).
*Change:* `@[json.names "snake_case"]` on a marked type (also `"camelCase"`, `"PascalCase"`, `"SCREAMING_SNAKE_CASE"`, `"kebab-case"`), for its keys and its words; `@[json.name]` still wins on any one. On the type only, never for a file or a program.
*Effect:* a type for an outside API reads like one of ours. The names are fixed when the type is checked, show in the outline and on hover, and a clash is a compile error; the read-back law is untouched.
**Recommend: yes.** If no: names stay one by one, which works and is noisy.

**Q2. A case that keeps a word we don't know?**
*Problem:* a list of words in somebody else's API grows (GitHub says so in its rules; Stripe lists about a hundred payment methods). Today one new word fails the whole answer, or the field is a `Text` and the compiler no longer checks the words we do know.
*Change:* `| @[json.other] Other (word: Text)` on one case: an unknown word, or an object with an unknown tag, is read into it and the text kept. A type without it stays closed, as now.
*Effect:* a `match` handles the known words by name and must say what to do with the rest. The read-back law for such a type gains one condition: the kept word isn't a known one.
**Recommend: yes, keeping the text** (serde and Kotlin drop it). If no: a hand codec of eight lines a type, with the same condition and no theorem.

**Q3. How a field says its form: one general annotation, or a name for each?**
*Problem:* seconds, milliseconds, a decimal in quotes, and whatever comes next (a duration, base64) are each "this field's value is written another way". A mark for each (`@[json.seconds]`, `@[json.millis]`, …) is a compiler change and a decision every time.
*Change:* `@[json.as Json.seconds] created: Instant`: the field names a codec value. std gives the common values, each with its read-back theorem; a program or library can give its own. Numbers keep their short marks (`json.text`, `json.digits`), plus `@[json.either]` for "quoted or not" (D4242), since one name there covers four number types.
*Effect:* new forms arrive as library values, without touching the compiler or asking you; hand-written codecs stop needing a type of their own.
**Recommend: `json.as`, with `json.either` beside it.** If no: named marks, `json.seconds` and `json.either` first, each new one a question.

## 6. What I couldn't verify

- **The survey.** Most pages were read through a summarising reader that cut quotes short. Verbatim JSON was seen for Stripe (payment intent, payment method), DynamoDB, OpenWeatherMap, JSON-RPC, Kubernetes and a Slack message; GitHub's and Open Banking's examples in §4 are assembled from field lists, and JSON:API's and GraphQL's examples weren't seen. Not reached: Twitter v1.1, Elasticsearch, GeoJSON, FHIR, Shopify, AWS beyond DynamoDB. Stripe's statement that new fields don't break callers is from [typed-http-client.md](typed-http-client.md) §1.6, not re-found today. No source was found saying clients *must* accept unknown words; that lists grow in practice rests on GitHub's rule and the length of Stripe's list.
- **Milliseconds** as a time: not in any source read; included from general knowledge of JavaScript's clock.
- **The libraries.** Unison: not re-read (the Share page gave only its title). circe: compile-time complaints not found; the Scala 2 option names not checked. serde #1042, #1393, #1682, aeson #1084, #687, #306: titles from a search, pages not read. `serde_repr`, kotlinx's `@SerialName` on an enum's entries, Go's `omitzero` version: not verified. Lean: no search of its issues.
- **Ours.** How a marked type's `Json.IsFaithful` proof would take the law of a `json.as` value, and whether the law with a condition (§3.4) goes through as easily as the table suggests: not tried. The word-splitting rule for styles is stated, not tested against std's own field names. That `null` as a default breaks nothing in the existing examples: not run (no test suites in this lane). The times in §3.5 are guesses.
- **Counts of lines** in §4 are of the probe files as formatted, by eye.

## 7. Sources

All read on 26 December 2026.

- Stripe: [the PaymentIntent object](https://docs.stripe.com/api/payment_intents/object), [the PaymentMethod object](https://docs.stripe.com/api/payment_methods/object), [pagination](https://docs.stripe.com/api/pagination), [errors](https://docs.stripe.com/api/errors), [metadata](https://docs.stripe.com/api/metadata), [expanding objects](https://docs.stripe.com/api/expanding_objects).
- GitHub: [issues](https://docs.github.com/en/rest/issues/issues?apiVersion=2022-11-28), [breaking changes](https://docs.github.com/en/rest/about-the-rest-api/breaking-changes?apiVersion=2022-11-28).
- Slack: [Web API](https://docs.slack.dev/apis/web-api/), [conversations.history](https://docs.slack.dev/reference/methods/conversations.history), [retrieving messages](https://docs.slack.dev/messaging/retrieving-messages). Discord: [reference](https://docs.discord.com/developers/reference). Telegram: [Bot API](https://core.telegram.org/bots/api) (its first 100,000 characters).
- Google: [ProtoJSON format](https://protobuf.dev/programming-guides/json/). AWS: [DynamoDB AttributeValue](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_AttributeValue.html). Kubernetes: [API concepts](https://kubernetes.io/docs/reference/using-api/api-concepts/).
- OpenWeatherMap: [current weather](https://openweathermap.org/current). UK Open Banking: [Read/Write Data API Profile v3.1.11](https://openbankinguk.github.io/read-write-api-site3/v3.1.11/profiles/read-write-data-api-profile.html), [Balances](https://openbankinguk.github.io/read-write-api-site3/v3.1.11/resources-and-data-models/aisp/Balances.html).
- [JSON:API format](https://jsonapi.org/format/); [GraphQL, response](https://graphql.org/learn/response/); [JSON-RPC 2.0](https://www.jsonrpc.org/specification); [OpenAPI format registry](https://spec.openapis.org/registry/format/).
- serde: [container](https://serde.rs/container-attrs.html), [variant](https://serde.rs/variant-attrs.html) and [field](https://serde.rs/field-attrs.html) attributes, [enum representations](https://serde.rs/enum-representations.html), [flatten](https://serde.rs/attr-flatten.html); issues [#773](https://github.com/serde-rs/serde/issues/773), [#1183](https://github.com/serde-rs/serde/issues/1183); [serde_with](https://docs.rs/serde_with/latest/serde_with/).
- circe: [Configuration.scala](https://raw.githubusercontent.com/circe/circe/main/modules/core/shared/src/main/scala-3/io/circe/derivation/Configuration.scala), [ADTs](http://circe.io/circe/codecs/adt.html). jsoniter-scala: [README](https://github.com/plokhotnyuk/jsoniter-scala), [JsonCodecMaker.scala](https://raw.githubusercontent.com/plokhotnyuk/jsoniter-scala/master/jsoniter-scala-macros/shared/src/main/scala-2/com/github/plokhotnyuk/jsoniter_scala/macros/JsonCodecMaker.scala).
- aeson: [Types/Internal.hs](https://raw.githubusercontent.com/haskell/aeson/master/src/Data/Aeson/Types/Internal.hs), [Data.Aeson 2.3.3.0](https://hackage-content.haskell.org/package/aeson-2.3.3.0/docs/Data-Aeson.html).
- Lean: [Deriving/FromToJson.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Lean/Elab/Deriving/FromToJson.lean), [FromToJson/Basic.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Lean/Data/Json/FromToJson/Basic.lean).
- kotlinx.serialization 1.8.0: [json.md](https://raw.githubusercontent.com/Kotlin/kotlinx.serialization/v1.8.0/docs/json.md), [basic-serialization.md](https://raw.githubusercontent.com/Kotlin/kotlinx.serialization/v1.8.0/docs/basic-serialization.md), [polymorphism.md](https://raw.githubusercontent.com/Kotlin/kotlinx.serialization/v1.8.0/docs/polymorphism.md).
- Go: [encoding/json](https://pkg.go.dev/encoding/json), [the v2 discussion](https://github.com/golang/go/discussions/63397).
- Ours: `docs/syntax.md` ("Marks"), [deriving-from-shape.md](deriving-from-shape.md) §5, [declaring-marks.md](declaring-marks.md), [typed-http-client.md](typed-http-client.md), `crates/elab/src/std/Json`, `crates/elab/src/std/Spelling`, `crates/elab/src/marks.rs`.
