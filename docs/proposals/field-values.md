# A field as a value

SW-7788. A paper: nothing here is built. Each claim is marked **[run]**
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
