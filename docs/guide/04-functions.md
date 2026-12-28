# 4. Functions

## Lambdas and partial application

A lambda is written `x => body`, and one with several parameters `a b => body`. Functions are curried, as in Haskell or OCaml: `add 10` is a function waiting for the second number. A constructor is a function too.

<!-- snippet: functions.sw#lambdas -->
```stitchwort
def increment: Nat → Nat := n => n + 1

def add: Nat → Nat → Nat := a b => a + b

def addTen: Nat → Nat := add 10

test "lambdas" := [1, 2, 3].map (n => n * n) == [1, 4, 9]
test "partial application" := addTen 5 == 15
test "a constructor is a function" := [1, 2].map Some == [Some 1, Some 2]
```

`A -> B` is the type of functions from `A` to `B`, and `->` groups to the right: `Nat -> Nat -> Nat` is `Nat -> (Nat -> Nat)`.

A lambda passed as an argument needs brackets: `map (n => n * n) xs`. Without them, `map n => …` would be a lambda with two parameters, the first called `map`. The compiler warns about this (`W-LAMBDA-SHADOW`) when the first parameter hides a function in scope.

A lambda's parameter types come from where it is passed or, for one bound by `let`, from its body and how it is used afterwards: `let step := x => x + 1` needs no annotation, and in `let nameOf := person => person.name` followed by `people.map nameOf`, `person` is a `Person` because of the `map`. Looking something up with `.` waits until the type is known. If nothing ever says what it is, as here where `nameOf` is never used, it can't be looked up:

<!-- snippet: errors/unknown-receiver.sw -->
```stitchwort
type Person = { name: Text, age: Nat }

def headcount (people: List Person): Nat :=
  let nameOf := person => person.name
  people.length
```

<!-- output: check errors/unknown-receiver.sw -->
```text
[E-CANNOT-INFER] Error: can't tell what `person` is, so can't look up `.name`
   ╭─[ errors/unknown-receiver.sw:4:27 ]
   │
 4 │   let nameOf := person => person.name
   │                           ─────┬─────
   │                                ╰─────── its type isn't known yet here
   │
   │ Note: `.name` is looked up in the namespace of the value's type, so that type must be known where it's used: annotate it, as in `(p: Person) => p.name`, or write the function's full name
───╯
1 error: in `headcount`
```

Annotating it, `let nameOf := (person: Person) => person.name`, always works.

The same goes for a lambda passed to a function that takes a value of any type, where only what is piped afterwards says what the lambda takes. The standard library's `Sql.Choice.of` is one: in `Sql.Choice.of (tracking grams => { tracking, grams }) |> .with Parcels.tracking.expr |> .with Parcels.grams.expr`, the columns give `tracking` and `grams` their types.

A list of functions works too. In `let steps := [x => x + 1, y => y * 2]`, what is done with `steps` later settles what the functions take, and `let reads := [(.weight), (.count)]` is a list of functions that each read a field.

Nor does it matter how deep the function stands: `Some (x => x + 1) |> .map (f => f 2)` needs no annotation, nor do the functions in `[("next", x => x + 1), ("twice", x => x * 2)]` or in the arms of an `if`.

The functions in a list needn't perform the same abilities ([chapter 8](08-abilities.md)). With `ask: Nat -> {Ask} Nat` and `log: Nat -> {Log} Nat`, `[ask, log]` is a list of functions that may perform both, whichever comes first, and `if b then ask else log` is such a function.

A lambda bound by `let` with no type written may perform abilities ([chapter 8](08-abilities.md)): its body works out which. `let next := () => ask() + n` has type `() -> {Ask} Nat`, and each call `next()` asks again, so it can be called only where `Ask` is allowed.

## Type parameters

A lowercase name in a signature that isn't declared anywhere, like `a` here, is a type parameter: the function works for any type. You don't declare it; the compiler adds it, and works out what it is at each call:

<!-- snippet: functions.sw#generics -->
```stitchwort
def twice (f: a → a) (x: a): a := f (f x)

def firstOr (fallback: a): List a → a
  | [] => fallback
  | [x, .._] => x

test "twice" := twice increment 5 == 7
test "a is Text here" := firstOr "none" ["tea", "milk"] == "tea"
```

Type parameters are **implicit**: they're filled in by the compiler, not passed. Written out, they go in square brackets, and you can pass one by name when the compiler can't work it out, or to be explicit:

<!-- snippet: functions.sw#implicit -->
```stitchwort
def pairUp [a b: Type] (x: a) (y: b): (a, b) := (x, y)

test "implicit arguments are inferred" := pairUp 1 "one" == (1, "one")
test "or given by name" := pairUp [b := Text] 1 "one" == (1, "one")
```

The same applies to values that types depend on, such as the length `n` in `Vec a n` ([chapter 10](10-proofs.md)): a lowercase name used as a type's argument is bound for you.

A lambda can take implicit parameters too, written the same way, so that its body can name them. Without them, `x => x` still checks against `[a: Type] -> a -> a`: the compiler introduces the implicit parameter for it, unnamed. `[auto h: P] => …` takes an `auto` parameter ([chapter 5](05-interfaces.md)) likewise.

<!-- snippet: functions.sw#implicit-lambda -->
```stitchwort
def pairUpLambda: [a: Type] → [b: Type] → a → b → (a, b) := [a b: Type] (x: a) (y: b) => (x, y)

test "a lambda with implicit parameters" :=
  let flip := [a b: Type] (x: a) (y: b) => (y, x)
  flip 1 "one" == ("one", 1) ∧ pairUpLambda 1 "one" == (1, "one")
```

## Named arguments

Any parameter can be passed by name, `(name := value)`, in any order. A call that names arguments is the same call as the positional one. Leaving explicit parameters out makes a function of the ones left:

<!-- snippet: functions.sw#named -->
```stitchwort
def clamp (low high value: Nat): Nat :=
  if value < low then low
  else if value > high then high
  else value

test "by position" := clamp 0 10 50 == 10
test "by name, in any order" := clamp (value := 50) (high := 10) (low := 0) == 10
test "leaving some out" := [1, 50, 200].map (clamp (low := 5) (high := 100)) == [5, 50, 100]
```

Implicit parameters are named with square brackets, `[b := Text]`, as above. The language server completes parameter names after `(` and `[`.

A constructor's fields are named the same way, and so are its type's parameters, by the names in the type's header: they are implicit in the constructor, so they take square brackets. `Nil [a := Int]` is the empty list of integers, where nothing else says what its items are:

<!-- snippet: functions.sw#named-constructors -->
```stitchwort
type Pair (a: Type) (b: Type) = | MkPair (first: a) (second: b)

test "an empty list of integers" := (Nil [a := Int]).length == 0
test "the type's parameters by name" := MkPair [b := Text] [a := Int] 1 "one" == MkPair (1: Int) "one"
```

## Default values

An explicit parameter may have a default, written after `:=`, as a record field may ([chapter 3](03-data.md#default-values)). A call that leaves it out gets the default. Defaults are given by name, so a positional argument never lands on a defaulted parameter, and adding a default to a function never changes what existing calls mean:

<!-- snippet: functions.sw#param-defaults -->
```stitchwort
def price (base: Nat) (quantity: Nat := 1) (discount: Nat := 0): Nat := base * quantity - discount

test "defaults" := price 5 == 5
test "some by name" := price 5 (quantity := 3) == 15
test "any order" := price 5 (discount := 2) (quantity := 3) == 13
test "a call that leaves them out is a function of the rest" := [5, 8].map price == [5, 8]
```

A default may use the parameters before it. Every way of writing a call fills the defaults it doesn't name, so `price` is the function `base => price base 1 0` when passed as a value, as in the last test. A positional argument that would land on a defaulted parameter, `price 5 3`, is `E-DEFAULT-POSITIONAL`, which says to write `(quantity := 3)`. An `export def` can't have defaults yet ([chapter 11](11-running-and-shipping.md)).

## Dot notation

`x.f args` calls the function `f` in the namespace of `x`'s type, with `x` as its **first** argument. So a function declared as `def Point.shift (point: Point) …` reads like a method:

<!-- snippet: functions.sw#dot -->
```stitchwort
type Point = { x: Int, y: Int }

def Point.shift (point: Point) (dx dy: Int): Point := { x = point.x + dx, y = point.y + dy }

def Point.manhattan (point: Point): Nat := point.x.natAbs + point.y.natAbs

def origin: Point := { x = 0, y = 0 }

test "dot notation" := (origin.shift 3 (-4)).manhattan == 7
test "the same call, in full" := Point.manhattan (Point.shift origin 3 (-4)) == 7
```

`origin.shift 3 (-4)` is `Point.shift origin 3 (-4)`. There are no classes and no methods: dot notation is only a way of writing calls. It works for the library's types too (`xs.map f` is `List.map xs f`), and needs no import: the value's type picks the namespace. Nothing is searched for: if `f`'s first explicit parameter isn't a `Point`, `origin.f` is `E-DOT-NO-RECEIVER`, so a function meant to be called with a dot takes its main value first. A function in `Point`'s namespace that takes a `Point` but not first gets the warning `L-RECEIVER-FIRST`.

A function is a value too, and its namespace is `Function`: `distanceTo.uncurry` is `Function.uncurry distanceTo`, the function that takes the two arguments as a pair, so a chain keeps reading left to right, as in `stops.zipWithNext.sumBy distanceTo.uncurry`. `g.compose f` is `g ∘ f`, `g` after `f`. A record field that holds a function is still the record's field: `ops.step 3` applies it.

A constructor is a value of its type, so it takes dot calls too: `BirthYear.valid "2002"` is `Key.valid BirthYear "2002"`.

<!-- snippet: functions.sw#constructor-dot -->
```stitchwort
type Key = | BirthYear | IssueYear

def Key.valid (key: Key) (text: Text): Bool := match key with
  | BirthYear => text.length == 4
  | IssueYear => text.length == 4

test "a constructor takes dot calls" := BirthYear.valid "2002"
```

This reading applies only where nothing else is called `BirthYear`: a namespace, a type or a definition of that name comes first. A constructor with fields is a function until it is applied, so `(Box 3).area`, not `Box.area`.

A negative number as an argument needs no brackets when the `-` has a space before it and none after it: `f -4` is `f (-4)` and `f -x` is `f (-x)`. `n - 4`, `n-4` and `n- 4` are subtractions, so `n -4` for a number `n` is an error with a note saying so.

## Pipes

`x |> f a` is `f x a`: the value on the left becomes the **first** argument, as it does for dot notation. The library puts the main argument first for this reason (`List.map xs f`), so `x |> f a` and `x.f a` agree. A pipe whose right side starts with a dot is dot notation, so `|> .split ' '` calls `Text.split` on the value with `' '` as the separator:

<!-- snippet: functions.sw#pipes -->
```stitchwort
def wordLengths (line: Text): List Nat := line |> .split ' ' |> .filter (word => word ≠ "") |> .map .length

test "pipes" := wordLengths "the  quick fox" == [3, 5, 3]
```

A line may start with `|>` to continue the expression on the line above; this pipeline is short enough to stay on one line.

`|>` binds tighter than comparisons, `∧` and `∨`, and looser than `++`, arithmetic and application, as in Elixir and Gleam. So a comparison after a pipeline compares its result, and a pipe after `∧` takes only its own side:

<!-- snippet: functions.sw#pipe-precedence -->
```stitchwort
test "compare a pipeline" := [1, 2, 3, 4] |> List.filter (n => n % 2 == 0) == [2, 4]
test "a pipe after ∧" := wordLengths "" == [] ∧ ["a", "b"] |> .length == 2
```

The second test is `(wordLengths "" == []) ∧ ((["a", "b"] |> .length) == 2)`. To pipe the result of a comparison, bracket it: `(a == b) |> f`.

## Composition

`g ∘ f` is the function that runs `f`, then `g`: `(g ∘ f) x` is `g (f x)`. `<<` is the ASCII spelling of `∘`, and `f >> g` is the same function written in the order the steps run, so a pipeline of steps reads left to right. Each function can be a name, a lambda or a section (`.trim`), and a composite is a function like any other, to pass to `map` or to give a name:

<!-- snippet: functions.sw#composition -->
```stitchwort
def wordCount: Text → Nat := .trim >> .split ' ' >> .length

def wordCountBackwards: Text → Nat := .length ∘ .split ' ' ∘ .trim

test "composition" := wordCount "the quick fox" == 3 ∧ wordCountBackwards "the quick fox" == 3
test "a composite is a function" := ["a b", "c"].map (.split ' ' >> .length) == [2, 1]
```

`∘` binds tighter than arithmetic and looser than application, so `g ∘ f x` is `g ∘ (f x)`; to apply a composite, bracket it: `(g ∘ f) x`, or pipe into it: `x |> g ∘ f`. A chain of `∘` or of `>>` needs no brackets, but the two can't be mixed in one chain without them. If either function performs abilities, so does the composite. Laws about composites are in the proofs chapter.

## Sections

`.name args` with nothing before the dot is a short function: `.manhattan` is `p => p.manhattan`, and `.split ','` is `t => t.split ','`, which is `t => Text.split t ','`. As an argument, a section with arguments needs brackets:

<!-- snippet: functions.sw#sections -->
```stitchwort
def distances (points: List Point): List Nat := points.map .manhattan

test "a section is a function" := distances [origin, { x = 1, y = -2 }] == [0, 3]
test "with arguments" := ["a,b", "c"].map (.split ',') == [["a", "b"], ["c"]]
test "a section runs to the end of the expression" := ["ab", "", "c"].filter (.length > 1) == ["ab"]
test "an operator section" := [1, 5, 2, 8].filter (> 3) == [5, 8]
test "the argument on the right" := [1, 2].map (10 +) == [11, 12]
test "a bare operator" := [1, 2, 3].foldLeft 0 (+) == 6
```

A section that starts an expression takes the whole expression: `(.length > 1)` is `s => s.length > 1`, and `people.find (.id == id)` is `people.find (p => p.id == id)`. After a pipe, `xs |> .sum == 6` is `xs.sum == 6`. A section's argument is used once, at the start; to use it twice, write the lambda.

An operator with one operand left out is a function of that operand: `(== 'S')` is `c => c == 'S'`, `(> 3)` is `n => n > 3`, and `(10 +)` is `n => 10 + n`. This works for `+ * / % ++ = != == < <= > >= && || in !in <->`, not for `-`: `(- 1)` is the number negative one, so write `(.sub 1)` or `(n => n - 1)`. With no operand at all, an operator is a function of two arguments: `(+)` is `a b => a + b`, and `(&&)` is `a b => a && b`. There is no placeholder for an argument in the middle of an expression: write the lambda.

Where a library asks for a *field* rather than a function, a `FieldOf r a`, the same `.name` is the field itself: its name together with how to read it and how to replace it. That is how a library can know which field you mean (a database's column, a form's input) without its name being written a second time as text:

<!-- snippet: functions.sw#fields -->
```stitchwort
type Pet = { name: Text, legs: Nat }

def column (field: FieldOf Pet a): Text := field.at

def renamed (pet: Pet): Pet := (.name: FieldOf Pet Text).put pet "Rex"

test "a section is the field where one is expected" := column .name == "name" ∧ column .legs == "legs"
test "a field can replace what it names" := (renamed { name = "Fido", legs = 4 }).name == "Rex"
```

Only a field the record declares is one (`.weight.grams` for a field of a field): a function called with a dot isn't, and neither is a section with arguments ([syntax.md, A section as a field](../syntax.md#a-section-as-a-field)).

## Local definitions

A `def` can stand in a block, wherever a `let` can. It sees the variables above it, and can be recursive. It is lifted to a top-level definition named after its owner, so tests and proofs can refer to it from outside:

<!-- snippet: functions.sw#local -->
```stitchwort
def sumOfSquares (n: Nat): Nat :=
  def go: Nat → Nat → Nat
    | 0, total => total
    | Succ k, total => go k (total + Succ k * Succ k)
  go n 0

test "local definition" := sumOfSquares 3 == 14
test "named from outside" := sumOfSquares.go 2 0 == 5
```

A local definition whose name has a type in front, `def Nat.isBig`, is a *local method*: in the lines below it, dot notation on a value of that type finds it, so it reads as a method while using the values around it. It works on any named type, the library's included, and dot notation finds it only in its block; it can't take a name the type already has (`E-EXTENSION-CLASH`). Like any local definition it can be named from outside, with its owner's name in front of its full name (`above.Nat.isBig`), after the values it captures:

<!-- snippet: functions.sw#local-method -->
```stitchwort
def above (limit: Nat) (xs: List Nat): List Nat :=
  def Nat.isBig (n: Nat): Bool := limit < n
  xs.filter .isBig

test "a local method" := above 2 [1, 3, 5] == [3, 5]
test "a local method named from outside" := above.Nat.isBig 2 3
```

A theorem's proof can have local definitions too, and lemmas about them, but they belong to the proof: a proof is sealed, so nothing outside it can depend on how it was done, and naming `t.go` outside the proof of `t` is an error (`E-PROOF-PRIVATE`). If a helper is useful elsewhere, make it a top-level `def` or `theorem`.

There is no `where` clause; write local definitions before the line that uses them.

## Taking a value apart in a lambda

A lambda that does nothing but `match` on its parameter can be written as the cases alone: `match | Valid value => value | _ => 0` is `x => match x with | Valid value => value | _ => 0`. Written as a definition's whole body (`:= match` and the cases on the lines below), it is the same as writing the cases under the signature.

Two variations are for the commonest uses of a lambda like this. `match some` is for picking out the values of one shape, as Scala's `collect` does: each result is wrapped in `Some`, and the values no case matches give `None`, so it fits `filterMap`, `findMap` and any other function that takes an `a -> Option b`. `matches` is for testing: it gives `True` for the values a case matches (a case may leave out its `=> result`, which means `True`) and `False` for the rest.

<!-- snippet: functions.sw#clauses -->
```stitchwort
type Reading = | Valid (value: Nat) | Garbled (text: Text) | Missing

def Reading.score: Reading → Nat := match
  | Valid value => value
  | Garbled text => text.length
  | Missing => 0

def valid: Reading → Option Nat := match some | Valid value => value

def isMissing: Reading → Bool := matches | Missing

def sample: List Reading := [Valid 4, Garbled "xx", Missing, Valid 9]

test "a lambda written as its cases" :=
  sample.map (match
    | Valid value => value
    | _ => 0)
    == [4, 0, 0, 9]
test "a definition written as cases" := sample.map Reading.score == [4, 2, 0, 9]
test "keeping what matches" := sample.filterMap valid == [4, 9]
test "inline" := sample.filterMap (match some | Garbled text => text.length) == [2]
test "the first match" := sample.findMap (match some | Valid value => value * 10) == Some 40
test "testing a value" := sample.filter (matches | Valid _ | Missing) == [Valid 4, Missing, Valid 9]
test "a name is tested" := sample.count isMissing == 1

def bigValue: Reading → Option Nat := match some | Valid value if value > 5 => value

test "a condition on a case" := sample.filterMap bigValue == [9]

def isBig: Reading → Bool := matches | Valid value if value > 5

test "a condition alone" := sample.filter isBig == [Valid 9]
```

A plain `match` still has to cover every case; the `some` and `matches` are what say that the values left out are dropped or false. If the cases you write already cover every value, the compiler warns (`W-MATCH-TOTAL`), since a `match` says that better. The words `some` and `matches` are special only in these places, so a variable of that name works anywhere else. On one line, a `|` before `=>` joins patterns, so put cases that give different results on lines of their own.

A case may carry a condition, `| Valid value if value > 5 => value`: it applies only when the condition holds, and when it doesn't, the cases below it are tried. [Chapter 3](03-data.md#conditions-on-cases) explains conditions on cases in every kind of `match`; they work the same in these three forms. In `match some` and `matches` a value no case accepts is dropped or false, as one no pattern matches is. In `matches`, a case with a condition and no `=>` is true when the condition holds. In a plain `match`, a case with a condition covers nothing, so there must still be a case without one for the same values.

### Lints

The compiler notices a lambda that could be written this way, and says so. These suggestions are *lints*: each has a name (`match-some`), a code (`L-MATCH-SOME`) and a fix that writes the shorter form for you, as the same program (nothing it computes changes). `match-some` also finds a `match … with` written anywhere, even inside another match's arm, whose arms all give `Some e` or `None`: it suggests `x |> match some | p => e`, a convertible program rather than the same one, so `--fix` tries it first. `stitchwort check` shows the ones at level *warning*; `stitchwort lint` shows every lint, *hints* too, and fails if a warning-level one fires, so a clean run can be asked for. In the editor, a lint's fix is a quick fix on the lambda. `stitchwort lint --fix` makes every such fix in the project at once, checking first that each keeps the program the same; `--dry-run` shows the changes without making them, and `--fix=match-some` makes only that lint's.

<!-- snippet: lint.sw -->
```stitchwort
type Reading = | Valid (value: Nat) | Garbled (text: Text) | Missing

def valid (readings: List Reading): List Nat := readings.filterMap (reading =>
  match reading with
    | Valid value => Some value
    | _ => None)

@[allow "matches"]
def score (readings: List Reading): List Nat := readings.map (reading =>
  match reading with
    | Valid value => value
    | _ => 0)
```

<!-- output: lint lint.sw -->
```text
[L-MATCH-SOME] Warning: this lambda only matches on its parameter: write `match some |`
   ╭─[ lint.sw:3:69 ]
   │
 3 │ ╭─▶ def valid (readings: List Reading): List Nat := readings.filterMap (reading =>
   ┆ ┆
 6 │ ├─▶     | _ => None)
   │ │
   │ ╰────────────────────── write `match some | p => e`, without the `Some`s and the `None` arms
   │
   │     Note: `match some | p => e` is the lambda `x => match x with | p => Some e | _ => None`, the same term when `_ => None` is the only `None` arm and the last one, and otherwise a convertible term, so the hash may change (docs/syntax.md, "Clause lambdas"); the quick fix "Write `match some |`" does it
───╯
try: write `match some |`
[L-ALLOW-UNUSED] Hint: `matches` doesn't fire here, so this allows nothing
   ╭─[ lint.sw:8:3 ]
   │
 8 │ @[allow "matches"]
   │   ───────┬───────
   │          ╰───────── `matches` finds nothing in this declaration
   │
   │ Note: remove the attribute
───╯
[L-MATCH-LAMBDA] Warning: this lambda only matches on its parameter: write `match |`
    ╭─[ lint.sw:9:63 ]
    │
  9 │ ╭─▶ def score (readings: List Reading): List Nat := readings.map (reading =>
    ┆ ┆
 12 │ ├─▶     | _ => 0)
    │ │
    │ ╰─────────────────── write `match | p => e`, without the parameter and `match … with`
    │
    │     Note: `match | p => e` is the lambda `x => match x with | p => e`, the same term (docs/syntax.md, "Clause lambdas"); the quick fix "Write `match |`" does it
────╯
try: write `match |`
checked lint.sw
lints: 0 errors, 2 warnings, 1 hint
```

`@[allow "match-lambda"]` above a definition, theorem or instance silences that lint there, for code that reads better the long way; one that silences nothing is itself a hint (`allow-unused`), as on `score`, so stale ones get cleaned up. A project changes a lint's level in `stitchwort.yaml`:

```yaml
lint:
  levels:
    match-lambda: hint    # error | warning | hint | off
  exclude:
    - src/Generated.sw    # files no lint reports on
```

Four more lints look at values rather than lambdas: `to-set` (`xs.toSet` for `Set.fromList xs`, and `.toMap`), `option-map` (`.map` or `.flatMap` for a `match` that leaves `None` as `None`), `bool-compare` (`done` for `done == True`, `!done` for `done == False`, and the same for an `if` that gives `True` and `False`) and `is-empty` (`xs.isEmpty` for `xs.length == 0`, which walks the whole list). Their fixes write a new term, not the same one, so `stitchwort lint --fix` applies `to-set`'s only after checking that the new definition computes the same, and `bool-compare`'s and `is-empty`'s (justified by a std theorem each) only when you name them, `--fix=is-empty`. In the same way `sum-by` writes `xs.sumBy f` for `xs.map f |> .sum`, which adds as it goes instead of building the mapped list first. `product-by` does the same for `xs.map f |> .product`, writing `xs.productBy f`. `flat-map` writes `xs.flatMap f` for `xs.map f |> .concat`, which joins as it goes. And `get-or` writes `m.getOr key fallback` for a `Map`'s `m.get key |> .getOrElse fallback`; the two are convertible, so its fix applies without being named.

More lints are hints, shown by `stitchwort lint` and the editor, never by `check`. `named-arguments` notices a call that passes two or more number or boolean literals by position and writes the parameter names (`window items (atLeast := 1) (atMost := 3)`); the fix is the same term, so `--fix=named-arguments` keeps every hash. A helper that only builds a value from its parameters, such as `at 3 4` for a position, is left alone. `insert-new` notices `if seen.contains x then … else … seen.insert x …` on a `Set` and offers `match seen.insertNew x with | None => … | Some seen => …`, one lookup instead of two; it is proved equal, not the same term, so only `--fix=insert-new` applies it, and the trial refuses it if a proof about the function breaks. `comprehension` notices a `flatMap` whose lambda's body is a `map`, `flatMap` or `filterMap` over another lambda and writes the [comprehension](#list-comprehensions) for it; the fix is the same term, so `--fix=comprehension` keeps every hash. `conjunction-record` flags a theorem concluding four or more facts joined by `∧`, and the `.right.right.left` take-aparts of one in a proof: a proposition record with a name for each fact reads better, and has no fix, since its field names are yours to choose. Six more hints are small readability suggestions: `method-section` writes a lambda that only calls a dot chain on its parameter as a [method section](../syntax.md#method-sections) (`(entry => entry.fst.length)` as `.fst.length`), `range` writes `List.range a b` as `a ..< b`, `nonempty-brackets` writes `NonEmptyList.singleton x` and the record `{ head = x, tail = [y] }` as `[x]` and `[x, y]` where a `NonEmptyList` is expected, `set-operator` writes `a.union b` and `a.intersect b` on sets as `a ∪ b` and `a ∩ b`, and `membership` and `membership-list` write `List.Mem x xs`, `s.contains x` and `xs.contains x` as `x ∈ xs` or `x ∈ s`. `range`, `membership`, `set-operator` and the record form of `nonempty-brackets` write the same term; the others write one that computes the same, which `--fix` checks before it applies them. `shadow` flags a lambda parameter, pattern variable or `let` that hides a local of the same definition, and has no fix, since the new name is yours to choose; it leaves lambda parameters in a theorem's proof alone, where they restate the program's function. `unused-pattern` flags a name a pattern binds and nothing uses, in a match arm, a lambda's tuple pattern (`((guard, own)) => own.length`), a `let` pattern or a record pattern, and offers to write `_` there; the fix computes the same function but not the same term (a tuple pattern with `_` drops the projection it didn't need), so `stitchwort lint --fix=unused-pattern` tries it first. A name starting with `_`, a plain parameter and everything in a theorem's proof are left alone. `unused-ability` flags an ability a function's row names and its body never performs: `def turn (n: Nat): {Fail} Nat := n + 1` promises a failure it can't make, and dropping `{Fail}` leaves the plain type. It goes by what the ability checker itself moved into the row, so a call of a function whose row has the ability counts, and so does a call of a parameter whose written type has it, a name on its own that is run where it stands (`def failing: {Fail} Nat` named as `failing`, or a field read as `task.run`), and an effect-polymorphic call whose callback has it (`xs.map f` with `f: Nat → {Fail} Nat`), while `xs.map (x => x + 1)` performs nothing; a row that ends in a variable (`{Fail | e}`), `main`, an instance and an interface's method are left alone. Dropping the ability changes the signature, so the fix is proved equal and only `--fix=unused-ability` applies it. `unused-import` flags a name an `import` lists that nothing in the file looks up: after `|> .toSet |> .size` became `|> .unique.length`, `import Std (List, Nat, Set)` no longer needs `Set`, since dot calls and pipe sections are found from the value's type, not through an import. Its fix takes the name out of the list, or the whole `import` when it was the only name, and keeps every hash; `--fix=unused-import` applies it, and the editor's fix-all on save leaves it out, since an import is often written before its first use.

The lints are listed in the reference (`docs/syntax.md`, "Lints").

## List comprehensions

A comprehension builds a list from one or more others: `[for row in rows, column in columns => (row, column)]` takes every `row`, and for each every `column`, and gives the result after `=>` for each combination, in that order. It is shorthand for the calls you would write with `flatMap` and `map`, and it is exactly those calls: the compiler writes them, and goals, hovers and messages show them.

<!-- snippet: functions.sw#comprehensions -->
```stitchwort
def grid (height width: Nat): List (Nat, Nat) := [for row in 0 ..< height, column in 0 ..< width => (row, column)]

test "every row, then every column" := grid 2 3 == [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

def byHand (height width: Nat): List (Nat, Nat) :=
  (0 ..< height).flatMap (row => (0 ..< width).map (column => (row, column)))

test "the calls it stands for" := grid 2 3 == byHand 2 3

def diagonalFree (size: Nat): List (Nat, Nat) :=
  [for (row, column) in grid size size, if row != column => (row, column)]

test "a condition" := diagonalFree 2 == [(0, 1), (1, 0)]

def scores (readings: List Reading): List Nat := [for some (Valid value) in readings, let score := value * 10 => score]

test "only the values that match" := scores sample == [40, 90]

def bothEnds (spans: List (Nat, Nat)): List Nat := [for (start, stop) in spans => ..[start, stop]]

test "a spread joins each result in" := bothEnds [(1, 3), (5, 8)] == [1, 3, 5, 8]

def framed (values: List Nat): List Nat := [0, for v in values => v * 10, 99]

test "among other items" := framed [1, 2] == [0, 10, 20, 99]
```

Between `for` and `=>` come the *qualifiers*, separated by commas. The first is always a generator:

- `p in xs` takes each element of the list `xs`, taken apart by the pattern `p` as a lambda's parameter is. `xs` may also be any container a spread takes (chapter 3): a `NonEmptyList` such as a group from `groupBy`, a `Set`, an `Option`, a `Map` (as `(key, value)` pairs) or a type with a `ToList` instance. It is read as its `.toList`, and the result is still a `List`. A later generator's list may use the names of earlier ones: `[for a in 1 ..= n, b in a ..= n => (a, b)]`.
- `if c` keeps a combination only when `c` holds.
- `let p := e` names a value for the qualifiers after it and the result.
- `some p in xs` keeps only the elements the pattern `p` matches, as `match some` does. A pattern that may not match every element must say so with `some`: without it, the compiler stops with `E-FOR-REFUTABLE` and offers the fix that writes it. `some` on a pattern that matches everything gets the warning `W-MATCH-TOTAL`.

A result written as a spread, `=> ..e`, joins the elements of each `e` in, as `..` does in a list: `[for line in lines => ..line.words]` is every word of every line, and `=> ..[a, b]` gives two elements for each combination. It stands for a `flatMap` in place of the last `map`.

A comprehension can also be one item among others in a list: `[0, for v in values => v * 10, 99]` joins its results in at that place, between the `0` and the `99`. It is exactly the spread `..[for v in values => v * 10]` written there, as an `if c => x` item is a spread (chapter 3), and like that one it ends at the next comma: in `[for x in xs => x, y]`, `y` is one item, there once. Its result is an element or a spread, not a guarded item: a condition goes among the qualifiers.

The names a comprehension binds are seen only inside its brackets. The lists, conditions and result may use abilities, which run in loop order: `[for line in lines => Fail.need line.toNat "bad line"]` fails at the first bad line. A comprehension always makes a `List`; for a set, follow it with `.toSet`. A long one is formatted with each qualifier on its own line under the first, and the result below.

## Steps that may find nothing: `let x <- e`

A function that looks two or three things up, and gives up if any is missing, returns an `Option`. Each step could be a `match` with a `None => None` arm, or a `flatMap` holding the rest in a lambda; `let x <- e` writes it as a list of steps instead. It takes the value out of the `Option` `e` for the rest of the block, and if `e` is `None`, so is the whole block:

<!-- snippet: functions.sw#let-arrow -->
```stitchwort
def stock: List (Text, Nat) := [("apples", 4), ("pears", 0)]

def prices: List (Text, Nat) := [("apples", 30), ("plums", 50)]

def lookup (table: List (Text, Nat)) (item: Text): Option Nat := table.find (((name, _)) => name == item) |> .map .snd

def valueOf (item: Text): Option Nat :=
  let count <- lookup stock item
  let each <- lookup prices item
  Some (count * each)

test "both found" := valueOf "apples" == Some 120
test "no price" := valueOf "pears" == None

def valueByHand (item: Text): Option Nat :=
  lookup stock item |> .flatMap (count => lookup prices item |> .map (each => count * each))

test "the flatMap and map it stands for" := valueOf "apples" == valueByHand "apples"

def checkedDigit (c: Char): Result Nat Text := c.digitValue.toResult "not a digit: ${c}"

def twoDigits (first second: Char): Result Nat Text :=
  let tens <- checkedDigit first
  let ones <- checkedDigit second
  Ok (tens * 10 + ones)

test "the first error passes on" := twoDigits '4' 'x' == Err "not a digit: x"
```

It is shorthand for the `flatMap` and `map` you would write by hand, as `valueByHand` does, and it is exactly those calls: goals, hovers and messages show them, and the `Option` lemmas apply. A `Result` works the same way, passing the first `Err` on. Ordinary lines, `match`es and `let x := e` may sit between the steps, and the pattern after `let` may take the value apart, `let (name, count) <- …`, as long as it matches every value. `←` is the same arrow. In a function that may perform an ability, the steps after an arrow may perform it too ([chapter 8](08-abilities.md#failing-fail-and-abort)).

The block gives an `Option` (or a `Result`) itself, so its last line is one, written out: `Some (…)`, `Ok (…)`, or a call that gives one. Leave the `Some` off and the compiler says so:

<!-- snippet: errors/let-arrow-unwrapped.sw -->
```stitchwort
-- A block that reads an `Option` with `<-` gives an `Option`: its last line
-- says so, with `Some`.
def next (counts: List Nat): Option Nat :=
  let first <- counts.head
  first + 1
```

<!-- output: check errors/let-arrow-unwrapped.sw -->
```text
[E-TYPE-MISMATCH] Error: `+` works on `Nat`, `Int`, `Float` and `Rat`
   ╭─[ errors/let-arrow-unwrapped.sw:5:3 ]
   │
 5 │   first + 1
   │   ────┬────
   │       ╰────── but `Option Nat` is expected here
   │
   │ Note 1: on other types `+` is `Add.add`, and there's no `Add` instance for `Option Nat` here
   │
   │ Note 2: a block that reads an `Option` with `<-` gives an `Option`: write its last line as `Some (…)`
───╯
1 error: in `next`
```

Besides `Option` and `Result`, `<-` reads a value of any type of your own with a `Monad` instance, calling that instance's `flatMap` ([chapter 5](05-interfaces.md#interfaces-over-containers)). A list has one, so `let x <- xs` runs the rest of the block once for each element and joins the lists it gives; but a [list comprehension](#list-comprehensions) says that more directly, and a hint suggests the one that does: `let x <- xs; let y <- ys; if x < y then [(x, y)] else []` is `[for x in xs, y in ys, if x < y => (x, y)]`. What a `None` skips is the rest of its own block, so inside a lambda (`xs.map (x => …)`) it skips only that element's. As for `Option`, the steps after an arrow may perform the function's abilities. A function with `{Fail}` or `{Abort}` that wants a missing value to fail rather than to give `None` uses `.orFail` and `.orAbort` (chapter 8) instead of `<-`.

## Functions as values

Functions can be stored in lists and records, passed and returned like any other value:

<!-- snippet: functions.sw#higher-order -->
```stitchwort
def applyAll (functions: List (Nat → Nat)) (start: Nat): Nat := functions.foldLeft start (value f => f value)

test "functions are values" := applyAll [increment, add 10, n => n * 2] 1 == 24
```

### Remembering a function's answers

A function stored in a record or handed to a loop may be called again and again on the same few arguments, and each call does the work again. `Function.memoiseOn keys f` does `f`'s work for every key in the set `keys` once, up front, keeps the answers in a `Map`, and returns a function that reads them; a key that isn't in `keys` just calls `f`. `Function.memoise f` does it for every value of a type with a `Finite` instance (`Bool`, a record of such types), and `Function.memoiseBelow n f` for the `Nat`s below `n`, read in a constant time from an `Array`.

<!-- snippet: functions.sw#memoise -->
```stitchwort
def slowSquare (n: Nat): Nat := (0 ..< n).foldLeft 0 (total _ => total + n)

def squareOf: Nat → Nat := Function.memoiseOn (0 ..< 10).toSet slowSquare

def squaresBelow (limit: Nat): List Nat := (0 ..< limit).map (i => squareOf (i % 10))

test "a memoised function agrees with the plain one" := squaresBelow 12 == (0 ..< 12).map (i => slowSquare (i % 10))
test "outside the keys it just calls the function" := squareOf 25 == slowSquare 25
```

Apply it once and keep the function. The table belongs to the function value, so `squareOf` above, a record field or an argument to a loop builds it once. `Function.memoiseOn keys f i` written fully applied where it runs again builds the table on every call, and that is slower than not memoising at all (10 times slower in a measurement). The library proves that the result is the function it wraps (`Function.memoiseOnSame keys f : Function.memoiseOn keys f = f`, and `memoiseSame`, `memoiseBelowSame`), so a proof about `f` carries over by one `rewrite`.

A recursion that asks itself for the same answers (paths across a grid, Fibonacci numbers) doesn't know its keys beforehand, so there is no table to build up front. `Memo.fix` lets the table fill as it goes. Write the recursion as one step, asking for each answer it needs with `Recall.recall key`, and `Memo.fix (depth := n) step key` works every key out once, keeping the answers in a `Map`; `depth` bounds how deeply recalls may nest, and a step that needs more gives `None`, so a cycle can't run forever.

<!-- snippet: functions.sw#memo-fix -->
```stitchwort
def pathsStep (cell: (Nat, Nat)): {Recall ((Nat, Nat)) Nat} Nat := match cell with
  | (0, _) | (_, 0) => 1
  | (Succ row, Succ column) => Recall.recall (row, Succ column) + Recall.recall (Succ row, column)

def gridPaths: Option Nat := Memo.fix (depth := 40) pathsStep (18, 18)

test "each cell is worked out once" := gridPaths == Some 9075135300
```

`Recall.unfold step depth key` is the same recursion with no table, which is what proofs talk about. The library proves the two agree: `Memo.fixSound` says a memoised answer is the plain one at some depth, and `Memo.fixComplete` says the memo finds every answer the plain recursion finds at its depth, so a proof about the plain recursion carries over to the memoised one.

More: [syntax.md, Definitions in detail](../syntax.md#definitions-in-detail), [Named arguments](../syntax.md#named-arguments), [Pipe forward](../syntax.md#pipe-forward-), [Method sections](../syntax.md#method-sections), [Local definitions](../syntax.md#local-definitions).
