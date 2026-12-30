# 3. Data

Stitchwort has two ways to declare a type of your own: a **variant** type, which lists the shapes a value can have, and a **record**, which has named fields. Both are declared with `type`.

## Variants

A variant type is like a sealed trait with case classes in Scala, or a discriminated union in TypeScript. Each **constructor** is one case, with its own fields:

<!-- snippet: data.sw#variant -->
```stitchwort
type Shape = | Circle (radius: Nat) | Rect (width: Nat) (height: Nat) | Dot

def Shape.area: Shape → Nat
  | Circle radius => 3 * radius * radius
  | Rect width height => width * height
  | Dot => 0

test "area" := (Rect 3 4).area == 12
```

A function over a variant is written as a list of **arms**, one per case. Each arm starts with `|`, matches a pattern, and gives the result after `=>`. The arms replace the `:=` body. Those arms take apart the arguments written after the colon, so a function written as arms needs at least one of them: `def Shape.area: Shape → Nat` as above, not `def area (shape: Shape): Nat` with the same arms, which is `E-ARITY` ("arms need an argument after the colon to match") because a parameter in brackets is fixed and no arm can match it. A named parameter can still come before the colon when an argument is left after it, `def area (scale: Nat): Shape → Nat`, and a function with every parameter named gives its body after `:=` as a `match`.

`def Shape.area` puts `area` in the namespace of `Shape`, which is what lets you call it with dot notation: `(Rect 3 4).area` means `Shape.area (Rect 3 4)` ([chapter 4](04-functions.md)).

A constructor applied to its fields is a value: `Rect 3 4`. Constructors start with a capital letter, and so do type names. Types can be recursive:

<!-- snippet: data.sw#recursive -->
```stitchwort
type Expr =
  | Num (value: Int)
  | Add (left: Expr) (right: Expr)
  | Mul (left: Expr) (right: Expr)
  | Neg (inner: Expr)

def Expr.value: Expr → Int
  | Num n => n
  | Add a b => a.value + b.value
  | Mul a b => a.value * b.value
  | Neg e => -e.value

test "evaluate" := (Add (Num 2) (Mul (Num 3) (Neg (Num 4)))).value == -10
```

A type can't hold itself in a `Map`, as an interpreter's closure would hold its environment (`env: Map Text Binding`): the compiler refuses it (`E-POSITIVITY`). Use `Map.Tree`, the search tree a `Map` is made of, with the same key and value types. It has `Map.Tree.empty`, `Map.Tree.insert`, `Map.Tree.get` and `Map.Tree.remove`, each taking the tree last. Unlike a `Map`, two trees with the same entries can have different shapes, which `==` tells apart.

<!-- snippet: data.sw#environment -->
```stitchwort
type Binding =
  | Bound (value: Int)
  | Function (body: Expr) (env: Map.Tree Text Binding)

def Binding.lookup (env: Map.Tree Text Binding) (name: Text): Option Binding := Map.Tree.get name env

def applyEnv: Map.Tree Text Binding := Map.Tree.insert "x" (Bound 1) Map.Tree.empty

test "a function holds its environment" :=
  Binding.lookup (Map.Tree.insert "f" (Function (Num 2) applyEnv) applyEnv) "f" == Some (Function (Num 2) applyEnv)
```

## Every case must be handled

The arms of a function, and the alternatives of a `match`, must cover every possible value. Leave one out and the program doesn't check:

<!-- snippet: errors/missing-case.sw -->
```stitchwort
type Shape = | Circle (radius: Nat) | Rect (width: Nat) (height: Nat) | Dot

def Shape.area: Shape → Nat
  | Circle radius => 3 * radius * radius
  | Rect width height => width * height
```

<!-- output: check errors/missing-case.sw -->
```text
[E-NONEXHAUSTIVE] Error: missing case: no arm matches `Dot`
   ╭─[ errors/missing-case.sw:4:3 ]
   │
 4 │ ╭─▶   | Circle radius => 3 * radius * radius
 5 │ ├─▶   | Rect width height => width * height
   │ │
   │ ╰───────────────────────────────────────────── an arm is missing here
───╯
try: add `| Dot => ?`
1 error: in `Shape.area`
```

This is what makes adding a constructor safe: the compiler lists every function that needs a new arm. A wildcard `_` matches anything, so a final `| _ => …` arm covers whatever is left, at the cost of that safety.

### Cases that can't happen

A case that can't happen needs no arm. Here `h` says the shape has an area, so it isn't a `Dot`:

<!-- snippet: data.sw#impossible -->
```stitchwort
def Shape.hasArea: Shape → Bool
  | Dot => False
  | _ => True

def Shape.width (shape: Shape) (h: shape.hasArea): Nat := match shape with
  | Circle radius => 2 * radius
  | Rect width _ => width

test "width" := (Rect 3 4).width byComputing == 3
```

For `Dot`, `h`'s type computes to `False = True`, an equation of two different constructors, which nothing can prove; so no one can call `width` with a `Dot`, and the compiler fills in that case itself. A caller passes the proof that its shape has an area: for `Rect 3 4` that is computing, `byComputing`. The arm can also be written, with `()` in place of the pattern for the value that can't exist and no `=>`: `match shape, h with` and the alternative `| Dot, ()`. If you write the arm with a proof instead (`| Dot => Void.impossible …`), the checker warns that the case can't happen and that the arm can be deleted; the editor fades it. Leave out a case that can happen and it's still an error that names it. [Chapter 10](10-proofs.md) has more on statements like `h`, and [syntax.md](../syntax.md#impossible-cases) the details.

## Records

A record has named fields. Two record types with the same fields are still different types.

<!-- snippet: data.sw#record -->
```stitchwort
type Person = { name: Text, age: Nat }

def ada: Person := { name = "Ada", age = 36 }

def Person.birthday (person: Person): Person := { person | age = person.age + 1 }

def newborn (name: Text): Person := { name, age = 0 }

test "read a field" := ada.name == "Ada"
test "update" := ada.birthday.age == 37
test "the original is unchanged" := ada.age == 36
test "field punning" := (newborn "Grace").age == 0
```

- `{ name = "Ada", age = 36 }` builds a record. Its type comes from where it's used: a signature, an argument's type, an annotation such as `({ … }: Person)`, or something later in the declaration, such as the other side of `==`. Only when nothing says it does the compiler look at the field names: the one record type in scope with exactly those fields. With none, or two, it asks for an annotation.
- `ada.name` reads a field.
- `{ person | age = … }` is a copy with some fields replaced. Values are never changed in place, so the original is untouched.
- A field name alone, as in `{ name, age = 0 }`, is short for `name = name`.

A record can't have a field of its own type and nothing else to stop it: `type Co (a: Type) = { head: a, tail: Co a }` has no values, since building one needs one first. The compiler accepts it but warns (`W-NO-VALUES`, the same for a variant type whose every constructor has such a field). Give a variant an end case (`| End | Node …`), or for an endless sequence use a function from the position, `{ at: Nat -> a }` (`examples/accept/no-values-warning.sw`).

The house style writes a record type on one line, with a comma after each field but the last, as above, when the whole declaration fits in 80 characters; a longer one goes one field a line, with a comma at the end of each line, no comma after the last field, and the closing brace in column 0. A data type's constructors follow the same 80-character rule, one `|` line each when they do not fit.

Give the nouns of a problem types of their own, records by default, with the operations they support as methods. A `Pass` with a `seatId` method says more than a `List Bool` and a function on it, and a `Pass` can't be passed where a row number is wanted. Write a synonym ([below](#type-synonyms)) only where a type of its own would add nothing.

A record pattern takes the fields apart. `..` ignores the fields not named:

<!-- snippet: data.sw#record-patterns -->
```stitchwort
def Person.label: Person → Text
  | { name, age } => "${name} (${age})"

def isAdult: Person → Bool
  | { age, .. } => age ≥ 18

test "label" := ada.label == "Ada (36)"
```

### Default values

A field may have a default value, written after `:=` (so may a function's parameter, [chapter 4](04-functions.md#default-values)). A literal can then leave it out:

<!-- snippet: data.sw#defaults -->
```stitchwort
type Query = { text: Text, limit: Nat := 10, caseSensitive: Bool := False }

def simple: Query := { text = "tea" }

test "defaults fill in" := simple.limit == 10 ∧ ¬simple.caseSensitive
test "or are given" := ({ text = "tea", limit = 3 }: Query).limit == 3
```

Defaults are for building values. They don't make a field optional: every `Query` has a `limit`. Leaving out a field without a default is an error that says which fields do have defaults:

<!-- snippet: errors/missing-field.sw -->
```stitchwort
type Query = { text: Text, limit: Nat := 10, caseSensitive: Bool := False }

def everything: Query := { limit = 100 }
```

<!-- output: check errors/missing-field.sw -->
```text
[E-RECORD-FIELD] Error: this `Query` is missing `text`
   ╭─[ errors/missing-field.sw:3:26 ]
   │
 3 │ def everything: Query := { limit = 100 }
   │                          ───────┬───────
   │                                 ╰───────── every field without a default value must be given
   │
   │ Note: `limit` and `caseSensitive` have default values, so they may be left out
───╯
1 error: in `everything`
```

Use an `Option` field when a value can really be missing.

### Proof fields

A field can be a proof, a fact about the other fields ([chapter 10](10-proofs.md#types-that-mention-values)). A literal may leave a proof field out, and the compiler finds the proof the way it finds an `[auto]` argument's: from a fact in scope, such as an `if`'s condition, or by running a check when the values are known:

<!-- snippet: data.sw#proof-fields -->
```stitchwort
type Room = { width: Nat, height: Nat, wide: width ≠ 0, tall: height ≠ 0 }

def standard: Room := { width = 101, height = 103 }

def Room.of (width height: Nat): Option Room := if width ≠ 0 ∧ height ≠ 0 then Some { width, height } else None

test "a room needs a width" := (Room.of (width := 0) (height := 5)).isNone
```

In `standard`, `101 ≠ 0` and `103 ≠ 0` are checked by computing them; in `Room.of`, the `if` gives the branch both facts. A plain `Bool` test gives its facts too: `if side % 2 == 1 then { side } else …` fills `odd: side % 2 = 1`, and `!=` gives `≠`. A fact from a step that can fail does too: after `Fail.ensure (width != 0) "no width"`, `width ≠ 0` is known on the lines below. When no fact gives the proof, the field is missing, and the message says what it looked for; write it then, `wide = …`, or establish it first. Only proof fields are found: a field that holds data is always given, or has a default. An update finds one too, when it replaces a field that the proof is about: `if w ≠ 0 then { room | width = w } else room`.

A proof field takes no part in `==`, `<` or `"${…}"`: two rooms are equal when their data is, whatever the fact says and however each was proved, since two proofs of the same statement are interchangeable ([chapter 10](10-proofs.md)). So a type with a checked field compares like one without, and so does a record that holds one:

<!-- snippet: data.sw#proof-fields-equal -->
```stitchwort
test "rooms are compared by their data" := standard == { width = 101, height = 103 }

test "a different room" := standard ≠ { width = 101, height = 7 }
```

`Room.ext a b widthEq heightEq` is the theorem behind it: two rooms with equal widths and heights are equal.

### Constructors with named fields

A constructor can be declared with its fields in braces instead of brackets, and then it is built and matched by field name. The fields can have defaults. `Meeting { … }` builds a `Meeting` from named fields, in any order, and the pattern `Meeting { minutes, .. }` reads them:

<!-- snippet: data.sw#named-construction -->
```stitchwort
type Event =
  | Meeting { title: Text, minutes: Nat := 30, room: Text }
  | Reminder (title: Text)

def standup: Event := Meeting { title = "Standup", room = "Blue" }
def review: Event := Meeting { title = "Review", minutes = 60, room = "Red" }

def Event.length: Event → Nat
  | Meeting { minutes, .. } => minutes
  | Reminder _ => 0

test "default minutes" := standup.length == 30
```

A constructor called by position may leave out its last fields if they have defaults, as a function's call does: with `Square (side: Nat) (id: Text := "square")`, `Square 3` is `Square 3 "square"`. Arguments are matched to the fields in order, so a field with a default that comes before one without is given by position, or the call is a function waiting for the rest. Patterns still name every field, or use `..`.

When every constructor of a type has a field with the same name and type, it is a **shared field**: you can read it and update it without matching first. `title` is shared by both kinds of `Event`, `minutes` isn't:

<!-- snippet: data.sw#shared-fields -->
```stitchwort
test "every Event has a title" := review.title == "Review"

def retitled: Event := { standup | title = "Daily" }

test "shared-field update" := retitled.title == "Daily" ∧ retitled.length == 30
```

### Braces after a constructor

The way a constructor is declared decides what braces after it mean. A constructor declared with brackets, like `Some (value: a)` and most of your own, takes braces as an ordinary record argument, as a function does, in expressions and in patterns:

<!-- snippet: data.sw#braces-argument -->
```stitchwort
def found: Option Person := Some { name = "Ada", age = 36 }

def nameOr (fallback: Text): Option Person → Text
  | Some { name, .. } => name
  | None => fallback

test "braces are a record argument" := nameOr "nobody" found == "Ada"
```

One declared with braces, like `Meeting` above, takes braces as its own fields. So a record that you want to give such a constructor goes in brackets, `Guest ({ name = "Ada", age = 36 })`, or is given by its field, `Guest { person = { name = "Ada", age = 36 } }`; the error says so:

<!-- snippet: errors/constructor-braces.sw -->
```stitchwort
type Person = { name: Text, age: Nat }

type Booking = | Guest { person: Person }

def ada: Booking := Guest { name = "Ada", age = 36 }
```

<!-- output: check errors/constructor-braces.sw -->
```text
[E-UNKNOWN-FIELD] Error: `Guest` has no field `name`
   ╭─[ errors/constructor-braces.sw:5:29 ]
   │
 5 │ def ada: Booking := Guest { name = "Ada", age = 36 }
   │                             ──┬─
   │                               ╰─── `Guest` has no field `name`
   │
   │ Note 1: `Guest`'s fields are `person`
   │
   │ Note 2: `Guest` is declared with its fields in braces, so braces after it name its own fields; to build the `Person` it holds, write `Guest ({ … })`
───╯
1 error: in `ada`
```

Naming a bracket-declared constructor's fields works with named arguments instead, `Rect (height := 4) (width := 3)`, which also fill the defaults of fields left out.

## Patterns

Patterns nest, and lists have their own syntax: `[]` is the empty list, `[x]` a list of one, and `[x, y, ..rest]` a list of at least two, with the rest in `rest`. Numbers, characters and texts are patterns too. The arms are tried from top to bottom, so a general arm goes after the specific ones:

<!-- snippet: data.sw#nested-patterns -->
```stitchwort
def firstTwo: List Nat → Text
  | [] => "nothing"
  | [x] => "just ${x}"
  | [x, y, ..rest] => "${x} and ${y}, then ${rest.length} more"

test "list patterns" := firstTwo [1, 2, 3, 4] == "1 and 2, then 2 more"

def simplify: Expr → Expr
  | Add (Num 0) e => simplify e
  | Mul (Num 1) e => simplify e
  | Neg (Neg e) => simplify e
  | e => e

test "nested patterns" := simplify (Add (Num 0) (Neg (Neg (Num 5)))) == Num 5
```

The same brackets build lists. Besides the items themselves, `..xs` joins the list `xs` in at that place, and `if c => x` is an item that's there only when `c` holds:

<!-- snippet: data.sw#list-items -->
```stitchwort
def command (verbose: Bool) (files: List Text): List Text := ["build", if verbose => "--verbose", ..files, "--done"]

test "a guarded item" := command False ["a.sw"] == ["build", "a.sw", "--done"]
test "with it" := command True [] == ["build", "--verbose", "--done"]
```

`if c => x` is exactly `..(if c then [x] else [])`, so proofs about it reason about an `if`, as they would about the long form; `x` is computed only when `c` holds. A comma ends the guarded item: in `[if c => x, y]`, `y` is always there, and `if c => ..[x, y]` puts both under the condition. There is no `else` (an `if c then x else y` item is the ordinary expression).

`..` spreads more than lists: any container whose type has a `ToList` instance gives its items. An `Option` gives its value or nothing, a `NonEmptyList`, `Set`, `Array` or `Bag` its elements, and a `Map` its `(key, value)` pairs in key order:

<!-- snippet: data.sw#spread-containers -->
```stitchwort
def run (output: Option Text) (files: List Text): List Text := ["run", ..output, ..files]

test "with no output" := run None ["a.sw"] == ["run", "a.sw"]
test "with one" := run (Some "out.js") ["a.sw"] == ["run", "out.js", "a.sw"]
```

A spread at a library type is that type's `toList`, as if `..output.toList` had been written. A `Text` doesn't spread (write `..t.chars`), and neither does a type of your own until you give it an instance, `instance Span.instToList: ToList Span Nat := { toList = s => s.low ..< s.high }`; the error says so. Where a `NonEmptyList` is expected, a literal with a `NonEmptyList` spread in it builds one, `[..rings, inner]`, since it can't be empty.

Several patterns that give the same result are written in one arm with `|`. The alternatives may bind names, as long as every alternative binds the same ones (`| Cash amount | Voucher` is an error: `amount` would have no value for a `Voucher`):

<!-- snippet: data.sw#or-patterns -->
```stitchwort
type Colour = | Red | Yellow | Green | Blue

def Colour.isWarm: Colour → Bool
  | Red | Yellow => True
  | Green | Blue => False

def keyMove (key: Char): Option Text :=
  key
    |> match some
      | 'k' | 'w' => "north"
      | 'j' | 's' => "south"

test "or-patterns" := Colour.isWarm Yellow ∧ ¬Colour.isWarm Blue ∧ keyMove 'w' == Some "north" ∧ keyMove 'x' == None

type Payment = | Cash (amount: Nat) | Card (amount: Nat) | Voucher

def Payment.paid: Payment → Nat
  | Cash amount | Card amount => amount
  | Voucher => 0

test "binding or-patterns" := [Cash 5, Card 7, Voucher].map .paid == [5, 7, 0]
```

An arm with several alternatives is checked as if its body were written under each one. So a name may have a different type in each alternative, and the body must make sense for all of them: with `| Num n | Word n => n.toText`, `n` may be a `Nat` in one and a `Text` in the other, and `toText` is chosen for each alternative on its own: `Nat.toText` in one, `Text.toText` in the other. An error in the body says which alternative it is in and what the names are there ("this error is in the alternative `Word n`, where `n: Text`"), or that it is in each of them.

A text in quotes matches exactly that text, so a table of words reads as a table. On a `List Char` the same literal matches the list of its characters, which is what a hand-written lexer looks at; which one it means comes from the type of what is matched, as a number pattern's does. `"--" ++ rest` matches a text that starts with `--` and names the rest: `rest` is a `Text` when a text is matched, and the list of the remaining characters on a `List Char`. Only the start can be fixed: `name ++ ".sw"` and `"hello ${name}"` aren't patterns (`E-TEXT-PATTERN`), so to test how a text ends, use a condition (`| t if t.endsWith ".sw" =>`, below):

<!-- snippet: data.sw#text-patterns -->
```stitchwort
type Keyword = | Def | Theorem | Match

def keyword (word: Text): Option Keyword :=
  word
    |> match some
      | "def" => Def
      | "theorem" => Theorem
      | "match" => Match

def afterArrow: List Char → Option (List Char) := match some | "->" ++ more => more

def flagName: Text → Option Text
  | "--" => None
  | "--" ++ name => Some name
  | _ => None

test "text patterns" :=
  keyword "theorem" == Some Theorem ∧ keyword "the" == None ∧ afterArrow "->x".toList == Some ['x']

test "prefix patterns" := flagName "--all" == Some "all" ∧ flagName "--" == None ∧ flagName "-a" == None
```

`"def"` is the text made of `'d'`, `'e'` and `'f'`, so the match reads one character at a time, and words that start alike share the steps: `keyword` reads `"the"` three characters in before it knows it isn't `"theorem"`, and never compares whole texts. There are always other texts, so a match on texts needs a last arm with a variable or `_`, and says so if it hasn't one:

<!-- snippet: errors/text-missing-case.sw -->
```stitchwort
def keyword: Text → Nat
  | "def" => 1
  | "theorem" => 2
```

<!-- output: check errors/text-missing-case.sw -->
```text
[E-NONEXHAUSTIVE] Error: missing case: no arm matches texts other than "def" and "theorem"
   ╭─[ errors/text-missing-case.sw:2:3 ]
   │
 2 │ ╭─▶   | "def" => 1
 3 │ ├─▶   | "theorem" => 2
   │ │
   │ ╰──────────────────────── an arm is missing here
   │
   │     Note: text patterns can't list every text: add an arm with a variable or `_` in that position, such as a last arm `| _ => …`
───╯
try: add `| x => ?`
1 error: in `keyword`
```

`match` takes values apart in the middle of an expression. It can match several values at once, separated by commas:

<!-- snippet: data.sw#match -->
```stitchwort
def compareAges (a b: Person): Text := match Ord.compare a.age b.age with
  | Less => "${a.name} is younger"
  | Equal => "the same age"
  | Greater => "${a.name} is older"

def both (x y: Option Nat): Option Nat := match x, y with
  | Some a, Some b => Some (a + b)
  | _, _ => None
```

`Ord.compare` gives `Less`, `Equal` or `Greater`, a variant type of the library.

A `let` and a lambda's parameter can be patterns, as long as the pattern can't fail: a tuple or a record, not `Some x`. (A `let` line may use one that can, `let Some x := o else 0`, saying after `else` what happens otherwise; [chapter 2](02-values-and-definitions.md#blocks) shows it.)

<!-- snippet: data.sw#let-patterns -->
```stitchwort
def divide (n: Nat): Text :=
  let (quotient, remainder) := (n / 7, n % 7)
  "${n} = 7 * ${quotient} + ${remainder}"

def total (pairs: List (Text, Nat)): Nat := pairs.foldLeft 0 (sum (_, n) => sum + n)

test "let pattern" := divide 23 == "23 = 7 * 3 + 2"
test "lambda pattern" := total [("a", 1), ("b", 2)] == 3
```

`(a, b)` is a pair; `(a, b, c)` is a pair whose second part is a pair. A tuple type is written the same way: `(Text, Nat)`.

## Conditions on cases

An arm can carry a condition: `if` after the patterns and before `=>`. The arm is used only when its patterns match and the condition holds; when the condition is false, the arms below it are tried. It works in every kind of `match`: `match … with`, a function written as arms, and the forms in [chapter 4](04-functions.md#taking-a-value-apart-in-a-lambda).

<!-- snippet: data.sw#guards -->
```stitchwort
def grade: Nat → Text
  | score if score >= 90 => "distinction"
  | score if score >= 50 => "pass"
  | _ => "fail"

test "conditions on cases" := grade 95 == "distinction" ∧ grade 60 == "pass" ∧ grade 10 == "fail"

def share (total parts: Nat): Nat := match total, parts with
  | amount, count if count != 0 => amount / count
  | amount, _ => amount

test "a condition picks the arm" := share 12 4 == 3 ∧ share 12 0 == 12
```

The condition is also a fact in its arm, as in an `if` ([chapter 2](02-values-and-definitions.md#dividing-by-zero)): in `share`'s first arm `count != 0` is known, so a proof or an `auto` argument there can use it. One condition covers the whole arm. With several patterns (`| a, b if a < b =>`) it comes once, after the last, and with alternatives (`| 'a' | 'e' if strict =>`) it is tested for whichever alternative matched.

The compiler doesn't reason about conditions, so an arm with one covers nothing when it checks that every case is handled. Two conditions that between them cover every number still leave the case missing, and the message points at the guarded arms:

<!-- snippet: errors/guard-missing-case.sw -->
```stitchwort
def grade: Nat → Text
  | score if score >= 90 => "distinction"
  | score if score < 90 => "pass"
```

<!-- output: check errors/guard-missing-case.sw -->
```text
[E-NONEXHAUSTIVE] Error: missing case: no arm matches `_`
   ╭─[ errors/guard-missing-case.sw:2:3 ]
   │
 2 │ ╭─▶   | score if score >= 90 => "distinction"
 3 │ ├─▶   | score if score < 90 => "pass"
   │ │             ──────┬──────
   │ │                   ╰─────────────────── this arm has a condition, so it covers nothing
   │ │
   │ ╰─────────────────────────────────────── an arm is missing here
   │
   │     Note: an arm with `if` covers no case for sure: add an arm without `if` for these values
───╯
try: add `| x => ?`
1 error: in `grade`
```

End with an arm that has no condition, as `grade` does. Conditions can't perform abilities.

### A name written twice

Writing a name twice in one arm's patterns asks for those parts to be equal. The arm `| Exactly c, Exactly c` matches two `Exactly`s of the same colour:

<!-- snippet: data.sw#repeats -->
```stitchwort
type Requirement = | AnyColour | Exactly (colour: Colour) | Clash

def Requirement.merge: Requirement → Requirement → Requirement
  | AnyColour, other => other
  | other, AnyColour => other
  | Exactly c, Exactly c => Exactly c
  | _, _ => Clash

test "the same colour" := (Exactly Red).merge (Exactly Red) == Exactly Red
test "two colours clash" := (Exactly Red).merge (Exactly Blue) == Clash
```

It is the condition `| Exactly c, Exactly c2 if c = c2 =>` written for you, and the same program: a proof sees the fact `c = c✝` in the arm (`c✝` is the second `c`, which code can't name) and the arms below know it failed. Like any arm with a condition, it covers nothing when the compiler checks that every case is handled. The comparison is the type's `=`, so the type needs one (`DecEq`, which data types get without asking; functions have none). It costs what the comparison costs: `| tree, tree` compares two whole trees, node by node. Only names within the arm's own patterns compare: a parameter or a variable from outside the arm with the same name is hidden, as before. In the editor, hover on the second `c` says what it is compared with. Where a pattern can't fail, in a `let`, a lambda's parameters or a `for` without `some`, writing a name twice is an error, `E-PATTERN-REPEAT`.

The name in the arm's body is the first occurrence, which matters for recursion. In `| [a, a, ..rest] => dedupe [a, ..rest]`, the list `[a, ..rest]` is equal to the tail but isn't the tail itself (its head is the first element, not the second), so the compiler can't see the call getting smaller and reports `E-TERMINATION`. Name the second occurrence and recurse on it: `| [a, b, ..rest] if a = b => dedupe [b, ..rest]`.

The other way round, a hand-written `| (a, b) if a = b =>` is reported by the hint `L-GUARD-REPEAT`, whose fix writes `(a, a)` for you.

## Option instead of null

A value that may be missing has the type `Option a`, which is `Some value` or `None`. The type tells the caller to handle both, and the compiler checks that they do. The library has the usual helpers, so a `match` is often unnecessary:

<!-- snippet: data.sw#option -->
```stitchwort
def findAdult (people: List Person): Option Person := people.find isAdult

def adultName (people: List Person): Text := match findAdult people with
  | Some person => person.name
  | None => "nobody"

test "found" := adultName [newborn "Bo", ada] == "Ada"
test "with helpers" := (findAdult []).map .name |> .getOrElse "nobody" == "nobody"
```

`Result a e` is the same idea for operations that can fail with a reason: `Ok value` or `Err error`. [Chapter 6](06-namespaces-and-library.md) has more of both, and [chapter 8](08-abilities.md) shows `Fail`, which is often more convenient than returning a `Result` by hand.

## Two types with one constructor name

A constructor name means one thing in a file. If two types in the same file both have a constructor `Str`, a bare `Str` doesn't say which, even in a `match` on a `Doc` where you can see the type. It's an error, and in a pattern the message says which spelling the type calls for:

<!-- snippet: errors/constructor-clash.sw -->
```stitchwort
type Token = | Str (text: Text) | Name (text: Text)
type Doc = | Str (text: Text) | Line

def Doc.width: Doc → Nat
  | Str text => text.length
  | Line => 0
```

<!-- output: check errors/constructor-clash.sw -->
```text
[E-AMBIGUOUS] Error: `Str` could mean `Doc.Str` or `Token.Str`; this one matches a value of type `Doc`
   ╭─[ errors/constructor-clash.sw:5:5 ]
   │
 1 │ type Token = | Str (text: Text) | Name (text: Text)
   │                ─┬─
   │                 ╰─── `Token.Str` is declared here
 2 │ type Doc = | Str (text: Text) | Line
   │              ─┬─
   │               ╰─── `Doc.Str` is declared here
   │
 5 │   | Str text => text.length
   │     ─┬─
   │      ╰─── write `Doc.Str`
   │
   │ Note: a constructor name means one thing in a file: qualify it with its type, or rename one of them. Types that share constructor names are best kept in separate files, so that only code that uses both has to import both
───╯
1 error: in `Doc.width`
```

Write the type in front of the constructor. Names that aren't shared, `Name` and `Line`, stay short:

<!-- snippet: clash.sw#qualified -->
```stitchwort
type Token = | Str (text: Text) | Name (text: Text)
type Doc = | Str (text: Text) | Line

def Token.label: Token → Text
  | Token.Str text => text
  | Name text => text

def Doc.width: Doc → Nat
  | Doc.Str text => text.length
  | Line => 0
```

The same goes for a constructor that is named like one the prelude gives you. A file's own `type Cell = | Wall | None` hides `Option`'s `None` in that file, and the declaration warns (`W-CTOR-HIDES`) if the file also writes `Option.None`, which is still the library's. Goals and error messages write a clashing constructor in this qualified form too, so a goal you copy into your code checks.

The habit that avoids all this: keep types that share constructor names in separate files, a lexer's tokens in one and a printer's documents in another. Only code that really uses both, such as a function from tokens to documents, imports both, and writes `Token.Str` and `Doc.Str`. Or rename one of the constructors.

## Type synonyms

`type Name = SomeType` gives an existing type another name. Unlike a record, a synonym is interchangeable with what it stands for. It has a namespace of its own, so it can have dot-callable functions:

<!-- snippet: data.sw#synonyms -->
```stitchwort
type Grid = List (List Nat)

def Grid.width (grid: Grid): Nat := grid.map .length |> .maximum |> .getOrElse 0

test "a synonym is the type it names" := ([[1, 2, 3], [4]]: Grid).width == 3

def rows: List (List Nat) := [[1, 2], [3]]

test "found where the type doesn't say Grid" := rows.width == 2
```

A synonym's functions are found by dot notation where the value's type mentions the synonym: a `grid: Grid` parameter, a value annotated as `Grid`, a function's `Grid` result, and anything worked out from those, such as each element in `grids.map (grid => grid.width)` with `grids: List Grid`. Where it does find `Grid`, `List`'s functions still work too (`grid.length`): the synonym's namespace is tried first, then what it stands for.

A value whose type is a `Grid` without saying so, such as `rows: List (List Nat)` or `grids.concat` (a generic list function's result never keeps the synonym), looks in `List` first, and when `List` has no `width`, among the synonyms the file can see, its own and those it imports: `Grid` fits, so `rows.width` is `Grid.width rows`. A synonym from the file's own namespace beats imported ones, and if two imported synonyms fit with a `width` each, the call is ambiguous and the error lists them; write the one you mean, `Grid.width rows`.

A type mismatch names the type as you wrote it: `def g: Grid := 3` says it expected `Grid`, not `List (List Nat)` (`examples/reject/expected-type-as-written.sw`).

To make a new type that can't be mixed up with the old one (a `UserId` that isn't any `Text`), write `new` before it, below.

## Types of their own: `new`

`type GuardId = new Nat` makes a type that holds one `Nat` but is not a `Nat`, and not any other type over `Nat`: passing a `GuardId` where a `BadgeId`, or a plain number, is wanted is an error. Its name builds one and matches one, and `.value` takes the number out:

<!-- snippet: data.sw#new-types -->
```stitchwort
type GuardId = new Nat
type UserId = new Text

def guards: List GuardId := [99, 10, 42].map GuardId

def GuardId.next (id: GuardId): GuardId := match id with | GuardId n => GuardId (n + 1)

def naps: Map GuardId Nat := Map.fromList [(GuardId 10, 50), (GuardId 99, 30)]

test "built and read by name" := (GuardId 10).next.value == 11
test "compared and ordered by the value" := guards.sort == [GuardId 10, GuardId 42, GuardId 99]
test "a map key" := naps.get (GuardId 99) == Some 30
test "printed as the value" := "guard #${GuardId 10}, user ${UserId "u1"}" == "guard #10, user u1"
test "in a list, as written" := "${[GuardId 1]}" == "[GuardId 1]"
```

- `GuardId 10` builds one, `ids.map GuardId` builds many, and `| GuardId n => …` (or `let GuardId n := id`) takes one apart. Where a type is written, `GuardId` is the type.
- `==`, `<` and a `Map` key work, comparing the values: `a < b` is `a.value < b.value`, so a proof about ids can use what it knows about numbers.
- `${id}` prints the value, `10`; inside a list or a test's output it is shown as written, `GuardId 10`, so you can tell it from a number.
- A bare `10` where a `GuardId` is wanted is an error that says to write `GuardId 10`, and a `Nat` variable `n` one that says to write `GuardId n`; the other way round, write `id.value`. That is the point: `lookup 10` shouldn't compile when `lookup` takes a guard.
- A type parameter is allowed, `type Tagged (a: Type) = new a`.
- Underneath it is a one-field record, `{ value: Nat }`, so `{ value = 10 }` works too, and it costs nothing at run time: it is stored as its value, and crosses to JavaScript as the value (`export type GuardId = bigint`).

For a type where bare numbers are natural, the declaration can let them in with `with literals`; a variable of the base type still has to be wrapped:

<!-- snippet: data.sw#new-literals -->
```stitchwort
type Seconds = new Nat with literals

def timeout: Seconds := 30

test "a numeral is a Seconds" := timeout == Seconds 30
```

A range over a `new` type over `Nat` is a list of that type: `a ..< b` and `a ..= b` take both ends from the type (a bare number is the usual error, unless the type has `with literals`), and a comprehension over one works too. It is the `Nat` range of the values, mapped through the constructor, so the library's lemmas about ranges apply to `a.value ..< b.value`:

<!-- snippet: data.sw#new-ranges -->
```stitchwort
def Seconds.upTo (a b: Seconds): List Seconds := a ..< b

test "a range of seconds" := Seconds.upTo 3 5 == [Seconds 3, Seconds 4]
test "through, a comprehension" := [for s in Seconds 1 ..= Seconds 3, if s.value ≠ 2 => s] == [Seconds 1, Seconds 3]
```

In proofs, `arithmetic` treats a `new` type over `Nat` or `Int` as its number: `a < b` is `a.value < b.value`, an equation `a = b` is `a.value = b.value` (as a goal or a fact), and `Seconds n` has the value `n`:

<!-- snippet: data.sw#new-arithmetic -->
```stitchwort
theorem Seconds.lessTrans ∀ (a b c: Seconds) (h1: a < b) (h2: b < c): a < c := arithmetic
theorem Seconds.sameValue ∀ (a b: Seconds) (h: a.value = b.value): a = b := arithmetic
theorem Seconds.gap ∀ (a b: Seconds) (h: a.value + 3 < b.value): a < b := arithmetic
```

### Units: `with arithmetic`

A unit such as metres or seconds wants arithmetic, but only the kind that makes sense: two lengths add to a length, a number scales one, and one length over another is a plain number. `with arithmetic` gives exactly that, over `Nat`, `Int` or `Float`:

<!-- snippet: data.sw#new-units -->
```stitchwort
type Metres = new Nat with literals, arithmetic

def leg: Metres := 400
def lap: Metres := 2 * leg + 200

test "two of them add, and a number scales one" := lap - leg == 600
test "one over another is a plain number" := lap / leg == 2
test "a list of them sums" := [leg, lap].sum == 1400

theorem Metres.addComm ∀ (a b: Metres): a + b = b + a := arithmetic
theorem Metres.addLess ∀ (a b c: Metres) (h: a < b): a + c < b + c := arithmetic
```

- `a + b`, `a - b` and `a % b` are `Metres`; `2 * a`, `a * 2` and `a / 2` scale by a plain number; `a / b` is a plain `Nat`; `-a` is `Metres` where the base has negatives.
- `a * b` is an error, "`Metres` times `Metres` isn't `Metres`": an area isn't a length. Multiply the numbers, `a.value * b.value`, if that's what you mean.
- Metres and seconds still don't mix: `lap + 10` needs `with literals` (as here), and `lap + time` is an error.
- `.sum`, `.sumBy` and `Add.zero` work, through an `Add` instance made for the type; `arithmetic` proves things about them as about numbers.
- At run time, and in the JavaScript, it is the number's own arithmetic: `lap` is `2n * leg + 200n`.
- `with literals, arithmetic` may be written in either order.

More: [syntax.md, Records](../syntax.md#records), [`new` types](../syntax.md#new-types), [Field defaults](../syntax.md#field-defaults), [`match`](../syntax.md#match), and the design notes [records.md](../proposals/records.md) and [variant-fields.md](../proposals/variant-fields.md).
