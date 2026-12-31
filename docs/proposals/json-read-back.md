# A read-back law with a condition: the pilot (SW-8619)

**The question** (json-mapping.md §3.4). `Json.IsFaithful T` says that every
value of `T` is read back as it was written. A type with a time, a time in
whole seconds or an unknown word kept by `@[json.other]` can't have it. Would
one law for a type *and a property of its values*, "every value that has the
property is read back", be worth having in the library?

**The answer: it works, and isn't worth adding now.** No program in the
repository would use it, and where the program owns the type, a proof field
gives the law there already is, with nothing left for a caller to show.
The law isn't built; it is checked in [law.sw](json-read-back/law.sw) and
[proof-field.sw](json-read-back/proof-field.sw).

## What was tried

`When T codec keeps` is `Json.Faithful` with `keeps x` asked in front of
`fits` and `back`.

- **`IsFaithful` can't be defined as it with "always"** and leave its users
  alone: each proof would take one more argument. The two are equivalent
  (`faithfulIff`), so they could stand side by side.
- **The parts go together** as the ones there are: list, option, map, a
  record, both kinds of union, a type with a parameter. For a container the
  property is "every item has the item's". The library's part is about 130
  lines without docs, nearly all of it a second copy of `Faithful.sw`.
- **The proof of a type is no shorter.** A payment of five fields, one a time
  and one a kept word:

| | Lines | What a caller shows |
|---|---|---|
| by hand, as today (`Payment.byHand`) | 15 | the time is in range, the word is new |
| the law (`Payment.law`, `Reason.law` and its property) | 24 | the same |
| proof fields in the type (`Payment.faithful` and `Reason`'s part) | 30, and 2 fields | nothing |

- **It gains where values nest.** With the law, `List Payment` is one line of proof more (`Payments.readBack`).
  By hand it needs an induction of its own.
- **Who writes the property.** Best in the statement itself, where a reader
  sees at once what isn't read back:

```stitchwort
theorem Payment.law: IsWhen Payment (payment => payment.created.inTextRange ∧ payment.reason.unlisted)
```

  A mark could write it, as the and of its fields' properties, but only by
  the generator that §11 of deriving-from-shape.md describes and nobody has
  asked for, and each codec would have to name its own property.

## Why not

**There is no use for it.** Three places in the repository ask that JSON is
read back. The lending desk's file (`Desk.fileReadBack`) and the page tokens
in `Sql/PagingLaws.sw` hold no time, no seconds and no kept word. The third is
`Http.Endpoint.callServed`, below. The types that do hold a time or a kept
word (`examples/accept/json-mark-outside.sw`, `order-placed-at.sw`, the
guide's `json.sw`) are read from somebody else or sent to them, and state
nothing about a whole value.

**The condition has to be paid for by every caller.** Given a time to each of
the desk's loans, "every desk's file is read back" becomes "every desk whose
loans are all on a whole second", and each route that changes the desk then
needs a theorem that it keeps that (`Desk.lendKept`).

**A proof field pays once**, where the value is made:

```stitchwort
@[json]
type Payment = {
  …
  created: Instant,
  reason: Reason,
  dated: created.inTextRange,
  known: reason.isNew
}
```

`Json.IsFaithful Payment` then holds, the JSON is as before, and the reader
refuses nothing new: what it reads is in range, on a whole second, and never
a known word kept as unknown. A value made from the clock needs an `if`. It
doesn't suit a type that a program fills with moments it can't check.

## What is left

- **`Http.Endpoint.callServed` asked too much**, and has a sibling since:
  it wants *every* answer of the endpoint's type read back, though its proof
  used only the one that the handler gave. `Http.Endpoint.callServedOne` asks
  for that one, so an endpoint can answer a time
  ([endpoint-answers-a-time.sw](../../examples/accept/endpoint-answers-a-time.sw)).
- **The proofs with a time as text are touchy.** `rewrite` runs out of
  resources for some orders of its rules, and in a union when the rule is
  `moment.back` itself. A `let` with the type `Instant.read at.text = Some at`
  and the time early in the list works. The reason (SW-8659): the goal shows a
  field with a type of its own as its instance's functions
  (`Reason.%json%from (Reason.%json%to payment.reason)`), where the rule says
  `Json.valueOf (Json.dataOf payment.reason)`. The search over what the goal
  shows doesn't find the rule there, so the goal is computed; and that is too
  large as long as the time's text is in it. The rules for the time (`created`,
  `payment.dated`) go before such a rule.
- **When to look again:** the first program that stores nested values holding
  a time it can't restrict, and wants a theorem about them. `law.sw` is the
  library's part, to be named and documented.

Nothing here needs Matt.
