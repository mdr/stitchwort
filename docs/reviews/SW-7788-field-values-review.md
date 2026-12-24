# SW-7788 (a getter section as a `FieldOf`): review before merging

24 Dec 2026. Reviewed at fe510c67df with the lane's own release build;
baseline for timings is batch 37's compiler. Probes are in
[`SW-7788-probes/`](SW-7788-probes/) (`NAME.sw.txt`; `run.sh.txt` runs
them). Each finding says **[run]** or **[read]**.

## Verdict: merge

No way was found to get a `FieldOf` from a section whose name or place is
another field's, nothing that checked before can reach the rule, and the
cost is flat. Two small fixes are worth doing soon (1 and 2); one design
point is Matt's before the Sql library relies on field values (3).

## Findings

### Should fix

**1. A local variable called `byComputing` captures the generated proofs
[run, `b5.sw.txt`].**

```
def f (byComputing: Nat): FieldOf Parcel Text := .owner
def f2: Nat → FieldOf Parcel Text := byComputing => .owner
```

Both are refused: "expected `value = value`, but this has type `Nat`",
with the note "`{ record | owner = value }.owner = value` as written",
on code the user didn't write. `byComputing` can't be redefined at the
top level, but it is allowed as a parameter or lambda name, and the
generated literal names it as a plain variable (`self.var("byComputing")`
in `field_value.rs`). It should refer to the built-in in a way a local
can't shadow. `Std.FieldOf.then` is safe: a program can't add to `Std` or
`FieldOf`, can't name a namespace `FieldOf`, and can't have a local `Std`
(`b6.sw.txt`, `q2.sw.txt`). The `%record`, `%value` and `%other` names
never clashed with fields or parameters called `record`, `get`, `put`,
`steps`, `place` or `name`.

**2. The errors people will meet first say the wrong thing [run,
`c5.sw.txt`, `c8.sw.txt`, `c1.sw.txt`].**

- `wher (.owner.is "x")`, expected `Cond Parcel`: "this is a function, but
  the expected type is `Cond Parcel`", plus the note "a section's argument
  is used once, at the start of the expression: to use it twice, write the
  lambda". Nothing is used twice. The note is attached to every section
  checked against a non-function type (`names == [SECTION]` in
  `lambda_not_function`), though its comment says it is for a section
  inside another section's body. It was there before this lane, but
  sections against non-function types were rare until now. At the least
  drop the note here; better, where the section starts with a field read,
  say that a field can only be passed where a `FieldOf` is expected, as in
  `Sql.is (.owner) owner`.
- `def x: FieldOf Parcel Text := p => p.owner`: "this is a function, but
  the expected type is `FieldOf Parcel Text`", with no word that `.owner`
  is how a field is written.
- `.w.grams + 1` and `.owner` against `Option (FieldOf Parcel Text)` get
  the same "used twice" note.

### For Matt, before the Sql library switches to fields

**3. A `FieldOf` is an ordinary record, so its name can be replaced by
hand [run, `e2.sw.txt`].**

```
def honest: FieldOf Parcel Text := .owner
def forged: FieldOf Parcel Text := { honest | steps = [{ place = 1, name = "sender" }] }
def stepsOf: FieldOf (FieldOf Parcel Text) (List FieldOf.Step) := .steps
def forged2: FieldOf Parcel Text := stepsOf.put honest []
```

Both check; `forged.at == "sender"` while `forged.get` reads `owner`. So
"the name can't be paired with another field's getter" (the library's
doc) and "a field's getter and name can no longer disagree" (the paper,
on dropping `Sql.Table.whole`) hold for a field written as a section,
not for every value of the type. Nobody does this by accident, so it
doesn't block this merge. But if the Sql library drops its check that a
column reads the field it names on this ground, the ground is a
convention. The options: make `FieldOf` abstract with the compiler's
literal allowed in (then the claim is true of every value); or keep the
check in the libraries that need it; or accept the convention and say so
in the doc.

### Notes

**4. The place counts fields by a different test from the description
[read; attempted in `g1.sw.txt`].** `field_value.rs` skips
`field_erased` fields (a proof, or a type former such as `Nat → Prop`);
`derive_mark.rs` skips only fields whose sort is `Prop`. A record with a
field `p: Nat → Prop` before the field asked for would be one place out.
It can't be reached through `@[json]` today: such a field is
`E-MARK-FIELD`, and no instance can be given for it
(`E-INSTANCE-HEAD`). One shared function for "the fields a description
lists" would keep the two from drifting.

**5. `namesIn` goes by place, so it trusts the shape's order [read].** A
description written by hand that lists fields in another order would
give another field's name with no error. The derived ones are in
declaration order (checked with a proof field before, a renamed field, a
one-field record and nested records: `b4.sw.txt`, `n1.sw.txt`,
`d1.sw.txt`).

**6. A `new` type's `.value` is accepted as a field [run, `b9.sw.txt`,
`n1.sw.txt`].** `FieldOf Id Nat := .value` checks, with name `value`,
place 0, and `.id.value` gives `id.value`. `namesIn` through it is
`None` (the shape there is the number's, not a record's), so no wrong
name comes out. The doc says "only a record's own field"; either refuse
it or say it is one.

**7. A misspelt later step gets a different error from a misspelt single
step [run, `k1.sw.txt`].** `.gram` alone is `E-NOT-A-FIELD` ("`W` has no
field `gram`", listing the fields); `.w.gram` is the ordinary
`E-UNKNOWN-FIELD` ("did you mean `grams`?"), and so is `.ww.grams`.
Written by hand as `Std.FieldOf.then (.w) (.gram)` it is
`E-NOT-A-FIELD`. Both messages are right; the paper's "a name that isn't
a field … `E-NOT-A-FIELD`" holds for one step only. The likely cause
(not traced): inside `then` the later steps wait in the queue for the
middle type, and the second, navigation-only check of the whole section
as a function runs first and reports. That also answers item 6 of the
brief in part: for nested steps the second check can be the one that
reports, though I found no input where it fails and the field reading
would have passed.

**8. Smaller wording [run].**
- The record never known (`nameOf (.w.grams)`, `c6.sw.txt`): "can't tell
  what `.w` is applied to … annotate it, as in `(.w …: List Nat -> List
  Nat)`". For a field the annotation wanted is `(.w.grams: FieldOf Parcel
  Nat)`.
- `.owner.isEmpty` against `FieldOf Parcel Bool` (`c8.sw.txt`): "a field
  of `Text` is expected, which is a type with constructors", with the
  note about braces. True, but "`isEmpty` is a function of `Text`" is
  what the one-step message would say.
- The generated names show in errors as `record`, `record1`, `value`
  (`b5.sw.txt`).
- `(match o with | Some f => f | None => .sender).at` (`h1.sw.txt`):
  "this is a function, but the expected type is `_type`". A `match` with
  no expected type doesn't pass the first arm's type to the second; not
  this lane's, but fields will meet it.

## What I checked and found right

**The name and the place (1).** The name, the place and `put` are all
taken by name from the one constructor of the record the expected type
names; `get` is tied to `put` by `putGet`, which the kernel checks. Run:

- a proof field before the field (place skips it; JSON name right);
  `Unit` is a proposition here, so it is skipped by both counts;
- type parameters (not counted), a parameter known only from a later
  argument (`setTo (.item) 3 box`), a dependent record (fields before
  the dependency are fine, the depended-on one is `E-RECORD-UPDATE`);
- two records with a field of the same name at different places, a
  nickname of the record, a chain of nicknames, a nickname of `FieldOf`,
  a library record (`FieldOf.Step`), `Std.FieldOf` with no import;
- a method with a field's name can't be declared (`E-DUPLICATE`); a
  method as a step is `E-NOT-A-FIELD` at any position;
- `@[json.name]` at the top and nested, a one-field record, defaults, a
  function-typed field, a record holding itself;
- unions with shared fields, tuples, type variables: refused;
- an abstract type's field from outside its home: `E-ABSTRACT` (`BiMap`).

**What was accepted before (2) [read].** The rule's only entry is
`lambda_not_function`, which for a section could only return an error,
and it acts only when the expected type computes to the data type
`Std.FieldOf`, found by its full name. That type is new, so no program
that checked on batch 37 has an expected type that reaches it. In new
programs: sections stay functions under `map`, pipes and method calls in
the same expression as field sections; a section whose record is known
from a later or earlier argument waits and resolves; one never known is
`E-CANNOT-INFER`; `let f := .owner; heading f` is refused as the paper
says. Lists, pairs, `Some (.owner)`, `if` and `match` arms, defaults,
annotations and statements of theorems all take a field section.

**Cost (4) [run, user CPU, `check --no-cache`, one job].** Importing
`FieldOf` costs about 5.6 s once in an uncached check (the library file's
own proofs). On top of that, 300 definitions each:

| steps | 1 | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| passing | 6.39 | 6.55 | 6.52 | 6.66 | 7.03 |
| wrong type at the last step | 6.70 | 6.61 | 6.78 | 6.87 | 7.28 |

About 0.13 ms a step: linear. A failing section (unknown field, wrong
type) inside 3, 6, 9 and 12 nested `if`s or `match`es, 20 definitions:
6.28 to 6.56 s at every depth, against 6.24 to 6.47 s on batch 37. No
factor per level.

**The second check (6).** The function type it builds is right (the
result type quoted and shifted under the one binder, in the current
environment). Polymorphic records with a parameter solved later left no
unsolved unknowns; `lint` on the accept example gives no warnings. An
error inside the generated check leaves the navigation counter balanced
(`unnoted_in` restores it before `?`).

## What I didn't check

- Hover and go-to-definition, which the second check exists for: no
  editor run.
- The JavaScript and native runners, the check cache replaying a
  declaration that holds a field value, hash snapshots, the formatter.
- Any Rust test; no build was needed.
- Field sections inside tactics or other places that try a check and
  read its failure (`auto`, `cases … then`, hints): reasoned from the
  type being new, not run.
- The cause in finding 7 (no trace run), and a hand-written description
  with reordered fields (finding 5).
- A differential run of the examples against batch 37.
