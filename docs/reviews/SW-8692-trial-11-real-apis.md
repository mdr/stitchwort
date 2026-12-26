<!-- The newcomer's own report (SW-8692), 26 December 2026, unedited. The files it names were in a scratch folder. -->

# Trial 11: Stripe, GitHub and Jira from Stitchwort (SW-8692)

A newcomer's report. The program reads events, issues and tickets from three APIs, prints one report, and can refund a charge
and record it in the other two. It runs against pretend servers in Python. All 15 tests pass.

## The APIs and the pages used

- **Stripe**: [event](https://docs.stripe.com/api/events/object), [charge](https://docs.stripe.com/api/charges/object),
  [pagination](https://docs.stripe.com/api/pagination), [create a refund](https://docs.stripe.com/api/refunds/create),
  [errors](https://docs.stripe.com/api/errors), [rate limits](https://docs.stripe.com/rate-limits).
- **GitHub**: [issues](https://docs.github.com/en/rest/issues/issues?apiVersion=2022-11-28),
  [rate limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api?apiVersion=2022-11-28),
  [troubleshooting](https://docs.github.com/en/rest/using-the-rest-api/troubleshooting-the-rest-api?apiVersion=2022-11-28).
- **Jira Cloud v3**: its [OpenAPI document](https://developer.atlassian.com/cloud/jira/platform/swagger-v3.v3.json) (the HTML
  reference was cut off by the fetch tool), [search and reconcile](https://developer.atlassian.com/cloud/jira/platform/search-and-reconcile/),
  [rich text](https://developer.atlassian.com/cloud/jira/platform/apis/document/structure/),
  [rate limits](https://developer.atlassian.com/cloud/jira/platform/rate-limiting/).

From memory, not from a page: GitHub's `pull_request` key on the pull requests in a list of issues, its `link` header's
form, and that `customfield_10016` is often the story points. Stripe's dispute was not looked up either. The pages gave no
example JSON for GitHub, so its test JSON is written by me from the schema. "Missing" and "null" meaning different things for
Jira's `duedate` (not on the ticket's screen / not set) is my reading, not a sentence I found in the documents.

None of the three has money as a decimal string. I tried that apart, in `probes/p2.sw`.

## Times and lines

`date` at each step, 20:50 to about 21:03:

| Step | At |
|---|---|
| start | 20:50 |
| guide and `sw doc` read, APIs' documents read | 20:54 |
| types and clients of all three check | 20:57 |
| first run against the servers (all but one page right) | 20:58 |
| faults and creating | 20:59 |
| tests pass | 21:00 |

I am an AI agent, so these are not a person's times. In "cost" below I give compile-and-fix rounds instead of minutes.

Lines, without blanks and comments:

| | types | mapping by hand | client | other |
|---|---|---|---|---|
| Common | 1 | 23 | 27 | 4 |
| Stripe | 56 | 18 | 22 | 1 |
| GitHub | 38 | 6 | 29 | 1 |
| Jira | 49 | 15 | 33 | 12 |
| **all** | **144** | **62** | **111** | **18** |

The report and `main` are 108 lines more, and the tests about 125. The marks on the types are counted in "types".

## Every JSON shape

| API, field | What I wrote | Verdict |
|---|---|---|
| Stripe `amount_refunded`, Jira `nextPageToken` | `json.names "snake_case"` / `"camelCase"` | a mark |
| GitHub `created_at` as `opened`, `user` as `author` | `json.name` | a mark |
| Stripe `created`, unix seconds | `json.as Json.seconds` | a mark |
| GitHub `created_at`, ISO text | an `Instant` field | a mark |
| Jira `created`, `...50.000+0000` | `Json.Codec.formatted` | codec, 6 lines |
| Stripe `amount`, minor units | `json.digits` | a mark |
| Stripe `amount` + `currency` as one `Money` | left as two fields, and a method `charge.money` | awkward |
| Money as text, `"10.99"` (probe) | `Json.Codec.via` over `Text` and `Rat.ofText` | codec, 4 lines |
| Jira `customfield_10016`, `3.0`, `0.5` | codec over `Json` and `Rat.ofText` | awkward, 7 lines + `orNull` |
| Stripe event, tag `type` | `json.tag "type"`, `json.name "charge.failed"` | a mark |
| Stripe event, `id` and `created` beside the tag, kept for an unknown `type` | `alongside`, a combinator of mine (14 lines, reusable), and 5 lines | awkward |
| Stripe `data.object`, a wrapper I don't want | generic `Held` codec, and one named `def` for each type in it | codec, 6 lines, awkward |
| Stripe `customer`: id, whole object or `null` | codec over `Json`, `orNull`, `json.as`, `:= None` | awkward, 9 lines + `orNull` (8) |
| GitHub `labels`: text or object | codec over `Json` | codec, 5 lines + a type |
| Jira `id`: `"10000"`, but a number in `reconcileIssues` | `Json.Codec.via [inner := Json.eitherText]` for a `new Nat` | codec, 2 lines (`json.either` refused it) |
| Stripe `failure_code`, GitHub `state_reason`, may be `null` | `Option` | a mark |
| GitHub `pull_request`, there or not | `Option PullLink`, `isSome` | a mark |
| Jira `duedate`, missing or `null` | `Json.Patch Date` | a mark, but the name says something else |
| Stripe `metadata`, Jira `errors`, keys are data | `Map Text Text` | a mark |
| Stripe `status`, `reason`, GitHub `state_reason`, may grow | `json.other` | a mark, very good |
| Jira rich text, nested tagged tree | `json.tag`, a type that holds itself | a mark; an unknown node loses its children |
| `{data, has_more}`, cursor is the last item's id | a generic page type and a `next` of 2 lines | a mark, easy |
| `{issues, nextPageToken}` | `Client.pages` | a mark |
| `Link` header | `Client.linkedPages` | the library |
| `{error: {type, code}}`, `{message, errors: []}`, `{errorMessages, errors: {}}` | `refusedAs`, `refusedWith` | a mark |
| Form body with `metadata[case]` | `formRequest` (9 lines) through a `.request` hole | awkward |
| Keep the good items of a list where one doesn't read | not done | no way found but a codec by hand |

What I'd have wished to write, for the awkward ones:

- **Fields beside the tag.** A flatten mark: `type Event = { id: EventId, @[json.as Json.seconds] created: Instant,
  @[json.flat] news: News }`. Serde has `#[serde(flatten)]`; Go embeds a struct; in Kotlin a sealed interface's fallback class
  has the common fields; in TypeScript it is `{id, created} & News`.
- **Money from two keys.** The same mark, on `money: Money`.
- **Text or object, or null.** `@[json.or HasId (.id)] customer: Option CustomerId`, or an untagged union:
  `@[json.untagged] type Customer = | Id (id: Text) | Whole (whole: HasId)`. Serde: `untagged`. TypeScript: `string | {id: string} | null`.
- **A wrapper.** `@[json.in "object"] charge: Charge`, or a path, `@[json.name "data.object"]`.
- **A decimal.** `points: Option Rat` that just works. Go, Kotlin and TypeScript have it for floats, and Kotlin for `BigDecimal`.
- **A form.** `Path.from "refunds" |> .form RefundForm`, from a marked record. Go has `url.Values` and `PostForm`, TypeScript
  `new URLSearchParams`, Kotlin's Ktor `submitForm`.

## Findings, worst first

1. **`null` in an `Option` field breaks if the inner codec is by hand over `Json`** (fault, or a trap without a warning).
   `customer: Option CustomerId`, with a codec made by `Json.Codec.via` over `Json`, gets the `null` itself: `customer: expected
   an object, found null`. The docs promise that an `Option` field "may be missing or `null`". With a codec over `Text` it does
   work, so it depends on something the type doesn't show. A key left out works, so a test on hand-made JSON can pass and the
   first real answer fails. The way round is a codec for the whole `Option` (`orNull`), named by `json.as`, and then `:= None`
   too, because without the default a missing key is `missing field "customer"`. Cost: the only wrong result of my first run,
   and 3 rounds. The same would have hit Jira's estimate.
2. **An unknown event loses its id and time** (gap). `json.other` holds one `Text`, the tag. ``[E-MARK] `json.other` can't be used
   on `Unknown`: it has 2 fields``. Stripe adds event types all the time and those events have ids and times I must keep, if only to log them. The
   mark that should make a client safe against new kinds throws away what I need from them. The same in Jira: an unknown `panel`
   loses all text inside it. Even without the unknown case, common fields must be repeated in every constructor.
3. **`Json.unread` says "all read" when a codec is by hand** (fault). The guide says to use it to catch misspelt optional
   fields. For my `Event`, on the manual's charge with 5 keys that I don't read, it gives `Ok []`. It should say that it can't
   see inside. For Jira, where the codecs are marks, it was exactly right.
4. **The log's line doesn't say what is wrong inside a codec by hand** (confusing message). `problem.describe` gave `data[1]: refused
   by the type's own check`. The real reason was `...customer: expected an object, found null`, which has no secret in it: field and type
   names show elsewhere. I had to write a test to find out. A codec can't say which part of its message is safe.
5. **No form bodies** (gap). I found nothing about them in the guide, syntax.md or `sw doc Http`. The way round is a
   `.request` hole, which the docs of `Http.Request.to` mention for another purpose: build a whole `Request` with `method`, `path` and
   `query` that are ignored, encode the pairs yourself, set the content type yourself. Stripe, Twilio and every OAuth token
   call need this.
6. **`json.either` doesn't see through a `new` type** (gap). ``its type is `OrderId`, which has no whole number to read``, for
   `type OrderId = new SafeNat`. An id that is a number here and a string there is just what I'd make a `new` type for, and the
   guide teaches `new` for ids. For a `new Nat` marked `@[json]`, the message says to put `@[json.text]` "before its name", and a `new`
   type's field has no name to put it before.
7. **No decimals in JSON** (gap). ``its field `points` holds a `Float`, which has no `Json.Codec` ``, and I found no codec for `Rat`
   either. The message is right and says what to do, but what it asks for is 7 lines through `Json.parse`, `number.toText` and `Rat.ofText`,
   and then trap 1.
8. **Nothing waits for a rate limit** (gap, and the guide's). `retryAfter` gives a number, and the rest is mine: about 30 lines, GitHub's rule included. Wrapping
   a call isn't enough, since `Client.linkedPages` can't be wrapped a page at a time: a 429 on page 3 starts again from page 1. The answer
   is a handler round `Client.send`, which is lovely once found, but the guide shows no such handler. GitHub's limit is often a
   403 with `x-ratelimit-reset` in unix seconds, for which `isOutage` is false and `retryAfter` is `None`.
9. **One item that doesn't read loses its whole page and those after it** (gap). A ticket with no `summary` made all of the Jira part disappear.
   The pages before are kept, which is good. For a watcher I'd want the good items, and the bad ones as errors.
10. **A plain recursion over a JSON tree is hard** (confusing message). `content.map (.plain)` gives E-TERMINATION with the advice "write
    `x => Jira.Node.plain x` so the call can be checked". Doing that gives a second E-TERMINATION, which lists measures and fuel and not
    the answer: `decreasing Node.size node` and `content.attach.map (part => Node.plain part.value)`, in chapter 7. Two failed rounds.
11. **Constructor names clash between APIs** (gap). `Rejected` in GitHub's and Jira's results is E-AMBIGUOUS in the program that uses both, though
    the type of the value being matched is known. The advice, "keep types that share constructor names in separate files", isn't possible for the file
    that joins them. I named things `OtherState` and `OtherWhy` out of caution.
12. **`stitchwort search 'Text → Text'` didn't end** (fault). I stopped it after more than two minutes. With `--in Std.Http` another search
    took 6 seconds.
13. **Small ones.** `sw check src/Stripe.sw` says "there's no namespace `Common`" with `src/Common.sw` beside it: a path means a loose file,
    and the message doesn't say so. `n + 1` as a pattern in a tuple says only "expected `)`, but found `+`", while alone it has a good
    note (`Succ n`). A type with its constructor's name can't be used as `Made made`. `json.as` takes only a name, so a generic
    codec needs a `def` for each use. A page of four query values is `((((a, b), c), d)`; `Path.of` exists and I was lazy.

**Where a Stitchwort server is assumed.** Less than I expected. `problem.code` reads only the library's own error shape, and the docs say so. The
guide's fakes are routes made from the caller's own types, and the guide itself says that this can't find a misspelt name. A form
call can't be an `Endpoint`, since the guide says that a path with `.request` in it is refused (not tried). `Json.Patch` is named and explained for a server that
receives a PATCH, and is what a client needs for missing and null. All the examples of refusals are `{code, message}` or a
made-up tracker; none has the rate limits or the unions of a real API.

**https** wasn't counted, as told. It is of course what stops any real use.

**A proof.** One try, that a `TicketId` reads back from its JSON, by `byComputing`. It failed inside the library's codec with a long message.
I left it.

## Good

- Most of it worked the first time it ran. After it compiled, one bug was left (finding 1), and it was not a type I had got wrong.
- `json.other`, `json.names`, `Json.seconds`, `Map`, and errors with a path (`issues[1].fields: missing field "summary"`).
- `Problem`. That "not sent" and "no answer" differ is better than any client I have used. Half an answer was reported as `the other side
  closed the connection part-way through its answer`, and the pages read before it were kept.
- `Client.linkedPages`, and `signedIn` bound to one origin: three APIs' keys in one program, and none can go to the wrong one.
- Abilities: one handler gave every call its waiting, the pages in the middle included, and a test showed that it waited 7 seconds without waiting.
- Error messages, mostly. `did you mean toAsciiUpper`, and the import to add, written out.
- `Json.unread` where it works. It showed exactly what I was leaving out of Jira's answer.

## Would I use it for a real client?

Not yet, and not only for https. For an API whose JSON is tidy, yes: it is shorter than Kotlin with Ktor and safer than TypeScript.
For Stripe I'd be writing codecs by hand, and those are the parts where nulls, logs and `Json.unread` stop working.

The three changes that matter most:

1. **Make a codec by hand as good as a mark**: `null` in an `Option` is `None` whatever the inner codec is, the message keeps its path and field names
   in a log, and `Json.unread` says where it can't see.
2. **Flatten, and an untagged choice.** Common fields beside a tag, kept for unknown kinds too, and "text or an object".
   With those, 35 of my 62 lines of mapping would go (my estimate).
3. **What every real client needs, in the library**: form bodies, a handler that waits for rate limits with a rule you can give it, and decimals.

## Files

- `src/Common.sw` (money, codec helpers, form body, waiting), `src/Stripe.sw`, `src/GitHub.sw`, `src/Jira.sw`
- `src/Watch.sw` (report, `undo`, `main`), `src/WatchTests.sw` (tests with no network)
- `servers/pretend.py` (the three servers; `FAULT=none|rough|missing|half|stuck`), `try.sh FAULT [undo CHARGE CASE]` runs all
- `probes/p1.sw`, `probes/p2.sw` (small checks; some tests in them fail on purpose, to print a value)
- `log.md`
