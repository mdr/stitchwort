# 8. Abilities

A function's type says what it may do besides returning a value. `Nat -> Nat` is pure: it computes a number and nothing else. `Nat -> {IO} Nat` may also read input and print. The things in braces are **abilities**: sets of operations, such as printing, failing, logging or choosing. A function can only perform what its type lists:

<!-- snippet: errors/ability.sw -->
```stitchwort
import Std (IO)

def total (prices: List Nat): Nat :=
  IO.print "adding up ${prices.length} prices"
  prices.sum
```

<!-- output: check errors/ability.sw -->
```text
[E-ABILITY] Error: this may perform `IO`, which isn't allowed here
   ╭─[ errors/ability.sw:4:3 ]
   │
 4 │   IO.print "adding up ${prices.length} prices"
   │   ──────────────────────┬─────────────────────
   │                         ╰─────────────────────── `IO` isn't in the abilities of the enclosing function or handler
   │
   │ Note 1: add `IO` to the function's type (`-> {IO …} …`), or handle it
   │
   │ Note 2: to handle `IO`, give what performs it to a handler: `IO.simulate input (() => …)`
───╯
1 error: in `total`
```

Abilities are Stitchwort's version of algebraic effects, the design behind Unison's abilities and Koka's effects. The code that performs operations is plain, direct-style code: no monads, no `await`. What the operations *mean* is decided separately, by a **handler**. The same code can print its log in one place and collect it into a list in a test.

## Declaring an ability

An ability lists its operations. Each takes one argument (use `()` for none) and has a result:

<!-- snippet: abilities.sw#declare -->
```stitchwort
ability Log where
  say: Text → {Log} ()

def checkout (items: Nat): {Log} Nat :=
  say "checking out ${items} items"
  let price := items * 5
  say "the price is ${price}"
  price
```

`checkout` performs `say` twice. Each line of the block runs in order, and `let` lines run when they're reached, so a call meant for a handler goes inside the handler, not in a `let` above it.

## Handling it

A handler runs a computation and says what each operation does. `handle prog() with` takes a `return` clause, for when the computation finishes with a value, and a clause per operation. In `| say message, resume =>`, `message` is the operation's argument and `resume` is the rest of the computation from that point: call it with the operation's result to carry on.

This handler collects the messages in a list. Each clause returns a function that takes the messages said so far, which is how a handler keeps state. Each new message goes on the front (adding at the end would walk the whole list every time), so `said` is newest first and the `return` clause turns it round once:

<!-- snippet: abilities.sw#handle -->
```stitchwort
def collectLog (prog: () → {Log | e} a): {e} (a, List Text) :=
  let run: List Text → {e} (a, List Text) :=
    handle prog() with
      | return result => said => (result, said.reverse)
      | say message, resume => said => resume () [message, ..said]
  run []

test "collected" := collectLog (() => checkout 3) == (15, ["checking out 3 items", "the price is 15"])
```

Collecting what a computation reports is common enough that std has it ready made: `Std.Emit` is an ability with one operation, `Emit.emit`, and handlers such as `Emit.toList` that do what `collectLog` does for any kind of item ([syntax.md](../syntax.md#emit)). `Log` stays here because writing a handler is what this chapter teaches.

A few things to notice:

- **The computation is a thunk.** `collectLog` takes `prog: () -> {Log | e} a`, a function of no arguments, and the caller writes `() => checkout 3`. Passing `checkout 3` itself would run it at the call, before the handler is in place.
- **`{Log | e}` is "`Log`, plus whatever `e` stands for".** `e` is a row variable: the handler removes `Log` and passes every other ability through to its own type, `{e}`. So `collectLog` works around code that also prints, or fails.
- **The handler stays in place.** `resume` continues under the same handler, so later `say`s are caught too.

A handler that ignores the operation just resumes:

<!-- snippet: abilities.sw#ignore -->
```stitchwort
def quietly (prog: () → {Log | e} a): {e} a :=
  handle prog() with
    | return result => result
    | say _, resume => resume ()

test "ignored" := quietly (() => checkout 2) == 10
```

And one that prints performs `IO` in its clause, so its own type says `{IO | e}`:

<!-- snippet: abilities.sw#print -->
```stitchwort
def printLog (prog: () → {Log, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | say message, resume =>
      IO.print "log: ${message}"
      resume ()

def main(): {IO} () :=
  let price := printLog (() => checkout 4)
  IO.print "total: ${price}"
```

<!-- output: run abilities.sw -->
```text
log: checking out 4 items
log: the price is 20
total: 20
```

An operation's result can be anything the handler chooses. Here `next()` asks the handler for a number, and the handler threads a counter through, as a mutable variable would in another language:

<!-- snippet: abilities.sw#state -->
```stitchwort
ability Counter where
  next: () → {Counter} Nat

def label (names: List Text): {Counter} List Text := names.map (name => "${next()}. ${name}")

def counting (start: Nat) (prog: () → {Counter | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | next (), resume => count => resume count (count + 1)
  run start

test "numbered" := counting 1 (() => label ["tea", "milk"]) == ["1. tea", "2. milk"]
```

An operation takes one argument, so one that needs two things takes a tuple or a record. The clause can take it apart where it names it, as a `let` would:

<!-- snippet: abilities.sw#clause-pattern -->
```stitchwort
ability Courier where
  quote: (Text, Nat) → {Courier} Option Nat

def pretendCourier (prog: () → {Courier | e} a): {e} a :=
  handle prog() with
    | return result => result
    | quote (town, weight), resume => resume (if town == "Rockall" then None else Some (weight * 2))

test "a quote" := pretendCourier (() => quote ("Leeds", 21)) == Some 42
test "no service" := pretendCourier (() => quote ("Rockall", 21)) == None
```

The pattern has to match every value, since the clause answers every `quote`. To treat some arguments differently, use `if` or `match` inside the clause.

State kept by a handler like this is common enough that std has it ready made: `Std.State` is an ability with `get`, `put` and `modify`, and handlers `State.run`, `State.eval` and `State.exec` that start from a value and give back the final state, the result or both ([syntax.md](../syntax.md#state)). `Counter` stays here because writing a handler is what this chapter teaches; with `State`, the same numbering needs no ability of its own:

<!-- snippet: abilities.sw#std-state -->
```stitchwort
def labelWithState (names: List Text): {State Nat} List Text :=
  names.map (name => "${State.update (n => (n, n + 1))}. ${name}")

test "numbered with State" := State.eval 1 (() => labelWithState ["tea", "milk"]) == ["1. tea", "2. milk"]
```

The library's random numbers work this way. `Random.drawBetween 1 6`, `drawBelow`, `drawChance` and `draw` are `{State Nat}` functions, the state being the seed, and `Random.run seed prog` or `Random.eval seed prog` runs a computation from a seed. The same seed gives the same numbers, so a test can replay a game; in a program, `IO.randomSeed ()` gives a fresh seed ([syntax.md](../syntax.md#random)):

<!-- snippet: abilities.sw#std-random -->
```stitchwort
def twoRolls (): {State Nat} (Nat, Nat) := (Random.drawBetween 1 6, Random.drawBetween 1 6)

test "rolls are from 1 to 6" := (Random.eval 42 twoRolls).fst in 1 ..= 6 ∧ (Random.eval 42 twoRolls).snd in 1 ..= 6
test "the same seed replays" := Random.eval 42 twoRolls == Random.eval 42 twoRolls
test "the second draw starts from the first's seed" :=
  let (first, next) := Random.between 42 1 6
  Random.eval 42 twoRolls == (first, (Random.between next 1 6).fst)
```

## Effect polymorphism: `{e}`

A function that takes a callback can be polymorphic in the callback's abilities. `applyTwice` says its result performs whatever `f` performs, so it works for pure functions and effectful ones alike:

<!-- snippet: abilities.sw#polymorphic -->
```stitchwort
def applyTwice (f: a → {e} a) (x: a): {e} a := f (f x)

test "pure" := applyTwice (n => n + 1) 0 == 2
def loggedStep (n: Nat): {Log} Nat :=
  say "at ${n}"
  n + 1

test "with an ability" := collectLog (() => applyTwice loggedStep 0) == (2, ["at 0", "at 1"])
```

With a pure callback, `e` is empty and `applyTwice` is an ordinary pure function. This is how `List.map`, `List.filter`, the folds and the other list functions work, and `Option`'s and `Array`'s `map`, folds, `any`, `all` and `count`, `Array.modify` and `Array.tabulate`, `Text.count`, `Text.any` and `Text.all`, and `Map`'s and `Set`'s own `map`, `filter`, folds, `any`, `all`, `count` and `sumBy` and their searches `Map.find`, `Set.find` and `Set.findMap` (their effects run in key order): `xs.map f` takes an `f` that may perform abilities, such as reading or failing, and with a pure `f` it is the ordinary pure `map`. The effects run in list order, each element's once, and `any`, `all`, `find` and `takeWhile` stop calling `f` once the answer is decided.

A data type can carry callbacks with abilities too. Give it a parameter of type `Effects` (from `Std.Effect`), and use it as the row of its fields:

<!-- snippet: abilities.sw#effects-parameter -->
```stitchwort
type Hooks (e: Effects) = { before: Nat → {e} (), after: Nat → {e} () }

def withHooks (hooks: Hooks e) (step: Nat → Nat) (n: Nat): {e} Nat :=
  hooks.before n
  let result := step n
  hooks.after result
  result

def doubled (n: Nat): {Log} Nat :=
  withHooks { before = m => say "before ${m}", after = m => say "after ${m}" } (m => m * 2) n

test "hooks" := collectLog (() => doubled 5) == (10, ["before 5", "after 10"])
```

The row is worked out where the value is used; there's no syntax yet for writing a particular row, such as `Hooks {Log}`, as a type argument.

### Finding a function when you don't know its abilities

`stitchwort search` finds functions by the shape of their type, and abilities are part of a type. When you don't know which abilities a function performs, write `_` for its row: `{_}` is any abilities, none included.

```text
$ stitchwort search --in Std '() → {_} Int'
1 match for  () → {_} Int

int : () → {Parse Char} Int  Std.Parse  std/Parse/Chars.sw:59
    A whole number with an optional '+' or '-' in front, else "expected a number".
```

`{Parse _ | _}` is `Parse` and maybe more, as `{Log | e}` is in a type; `{Parse _}` is exactly `Parse`. A pattern may be just a computation type, `{Parse _ | _} Int`, which finds a value of that type of any shape. The results whose rows have fewer abilities you didn't write come first. A pattern without braces, `() → Int`, means a pure function, as the type does; when nothing pure matches, the search tries again with the abilities left open and says so. The details are in [syntax.md](../syntax.md#lemma-search-stitchwort-search).

## Failing: `Fail` and `Abort`

`Fail` is the library's ability for operations that can fail with a message, like exceptions, but visible in the type. `need` takes the value out of an `Option` or fails with a message, `ensure` fails when a condition is false, and `fail` fails wherever a value of any type is expected. `toResult` handles it, turning the computation into a `Result`:

<!-- snippet: abilities.sw#fail -->
```stitchwort
type Turn = { left: Bool, distance: Nat }

def Turn.parse (text: Text): {Fail} Turn :=
  let (direction, rest) := need text.uncons "expected a turn, got nothing"
  ensure (direction == 'L' ∨ direction == 'R') "expected L or R, got '${text}'"
  { left = direction == 'L', distance = rest.toNatOrFail }

def parseTurns (lines: List Text): {Fail} List Turn := lines.map Turn.parse

test "a turn" := toResult (() => Turn.parse "L68") == Ok { left = True, distance = 68 }
test "a bad turn" := toResult (() => parseTurns ["L1", "X2"]) == Err "expected L or R, got 'X2'"
test "an array stops at the bad turn" :=
  toResult (() => ["L1", "X2", "R"].toArray.map Turn.parse) == Err "expected L or R, got 'X2'"
test "a text stops at the bad character" :=
  toResult (() => "12x".all (c => if c == 'x' then fail "bad character" else True)) == Err "bad character"
test "a map stops at the bad value" :=
  toResult (() => (Map.fromList [(1, "L1"), (2, "X2"), (3, "Y3")]).map Turn.parse |> .size)
    == Err "expected L or R, got 'X2'"
test "context" :=
  toResult (() => Fail.context "line 2" (() => Turn.parse "R")) == Err "line 2: expected a whole number, got ''"
```

A check that fails is often written as an `if` line, an `if` with no `else` on a line of its own. Its branch, `fail …`, never comes back, so the line leaves the block when the condition holds, and the lines below run only when it doesn't; they know that, so `getLt`, which needs a proof that the index is in range, finds it:

<!-- snippet: abilities.sw#if-line-check -->
```stitchwort
def Row.at (tiles: List Char) (column: Nat): {Fail} Char :=
  if column >= tiles.length then fail "column ${column} is off the row"
  tiles.getLt column

test "in the row" := toResult (() => Row.at ['a', 'b'] 1) == Ok 'b'
test "off the row" := toResult (() => Row.at ['a', 'b'] 2) == Err "column 2 is off the row"
```

Whether an `if` line leaves the block is decided by its branch's type: a branch that can't return (`fail`, `Abort.abort()`, anything of the empty type `Empty`) makes it a check, the same as `if c then fail … else <the lines below>`; any other branch makes it a step, done when the condition holds, after which the lines below run either way (`if verbose then IO.print …`). `ensure c msg` returns `()`, so as the branch it makes a step, and the lines below learn nothing from it. A branch that gives a value can return, so `if xs.isEmpty then 0` with more lines below is an error: that exit keeps its `else`.

A `let` whose pattern may not match leaves the same way, with `else` and a failure: the lines below run only when the pattern matches, with its names bound ([chapter 2](02-values-and-definitions.md#blocks) has the version that gives a value instead):

<!-- snippet: abilities.sw#let-else-fail -->
```stitchwort
def priceOf (prices: Map Text Nat) (item: Text): {Fail} Nat :=
  let Some price := prices.get item else fail "no price for ${item}"
  price * 2

def firstMove (lines: List Text): {Fail} Text :=
  let [first, .._] := lines else fail "no moves"
  first.trim

test "a price" := toResult (() => priceOf (Map.fromList [("tea", 3)]) "tea") == Ok 6
test "no price" := toResult (() => priceOf (Map.fromList [("tea", 3)]) "cake") == Err "no price for cake"
test "no moves" := toResult (() => firstMove []) == Err "no moves"
```

For an `Option`, `need (prices.get item) "no price"` says the same in a call; `let … else` takes apart any pattern, a list's first item or a `Result`'s `Ok`, and can give a value instead of failing.

A `let` of a call that can fail tells the lines below what its result is. After `let first := xs.head |> .orFail "no items"`, they know `xs.head = Some first`, so `withHead`, which needs that fact, finds it with `auto`; `arithmetic` reads it too. The fact comes from the function's **spec**, a theorem named after it with `Spec` on the end that says what every result satisfies, in `Effect.Always`. The library states them for `need`, `Option.orFail`, `Result.orFail` (`r = Ok x`), `ensure` (`ok = True`, on a line of its own), `Text.toNatOrFail` and `toIntOrFail`, and the search results' `orFail` and `orNone`. Your own function gets one the same way, `lastItemSpec` for `lastItem`:

<!-- snippet: abilities.sw#let-spec -->
```stitchwort
def withHead (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first * 10

def headTimesTen (xs: List Nat): {Fail} Nat :=
  let first := xs.head |> .orFail "no items"
  withHead xs first

--| The last item of `xs`, or fail.
def lastItem (xs: List Nat): {Fail} Nat := xs.last.orFail "no items"

theorem lastItemSpec ∀ (xs: List Nat): Always (x => xs.last = Some x) (lastItem xs) :=
  Option.orFailSpec xs.last "no items"

test "head" := toResult (() => headTimesTen [4, 5]) == Ok 40
```

The fact has no name, so a goal lists it as `_: xs.head = Some first`. The spec can be anywhere in its function's module, above or below the calls: every declaration that names the function is checked after the spec, unless the spec's own proof uses it. It is there wherever the call runs: a `{Fail}` call's fact reaches the lines below it in an `{IO, Fail}` definition, in an effect-polymorphic `{Fail | e}` one, and in one that may not finish.

`Fail.context` puts a label in front of a failure's message. Other handlers: `Fail.toOption`, `Fail.orElse` (a default) and `Fail.recover` (a function of the message). `Option.orFail` and `Text.toNatOrFail` are dot-notation forms.

**Closing afterwards.** `Fail.closing acquire release body` runs `body` with what `acquire` gives and then `release` of it, also when `body` fails; the failure then goes on. If the release fails too, the message has both: the body's, `; then closing failed: `, the release's. It sees only `Fail`. The release does not run if a handler for another ability (an `Abort`, an ability of your own) drops the body from outside the call, and it runs twice if a handler outside resumes the body twice, as `Each.collectIn` does; turn other failures into `Fail` inside the body (`Abort.orFail`). For code with no other ability, `Fail.toResultClosing` says what it gives from what its three parts give.

`Fail.require` is `ensure` that keeps the check's result: `require ok msg` fails with `msg` unless `ok`, and gives the lines after it the proof that `ok = True`, for a check the rest of the function needs to prove something, such as a recursive call's decreasing measure. Bind it with `let { proof = positive } := require (rounds != 0) "ran out"`; the proof comes in a `ProofBox`, since an effectful function can't return a proof itself. Where no proof is needed, `ensure` is simpler.

`Abort` is the same without a message, for code where the reason doesn't matter:

<!-- snippet: abilities.sw#abort -->
```stitchwort
def halfOf (n: Nat): {Abort} Nat :=
  Abort.ensure (n % 2 == 0)
  n / 2

test "abort" := Abort.toOption (() => halfOf 6) == Some 3 ∧ Abort.toOption (() => halfOf 7) == None
```

`Throw` is `Fail` with an error of your own type in place of the message, for a refusal the caller is meant to tell apart: the row says which errors, `{Throw OrderError}`, and a `match` on the error must cover every one. It isn't a default name, so a file that uses it has `import Std (Throw)`. `Throw.throw`, `Throw.ensure` and `orThrow` stop; `Throw.toResult` and `Throw.recover` handle; `Throw.mapError` changes the error's type where one layer calls another, since a row holds `Throw` at one type only; and `Throw.orFail` turns an error nobody will answer into a `Fail`:

<!-- snippet: abilities.sw#throw -->
```stitchwort
type OrderError = | OutOfStock (item: Text) | TooMany (asked: Nat)

def reserve (stock: Map Text Nat) (item: Text) (asked: Nat): {Throw OrderError} Nat :=
  Throw.ensure (asked ≤ 10) (TooMany asked)
  let onHand := (stock.get item).orThrow (OutOfStock item)
  if onHand < asked then Throw.throw (OutOfStock item)
  onHand - asked

def OrderError.status: OrderError → Nat
  | OutOfStock _ => 409
  | TooMany _ => 422

def tea: Map Text Nat := Map.fromList [("tea", 3)]

test "reserved" := Throw.toResult (() => reserve tea "tea" 2) == Ok 1
test "refused, and how" := Throw.toResult (() => reserve tea "cake" 1) == Err (OutOfStock "cake")
test "each refusal has its status" :=
  [1, 4, 50].map (asked => Throw.recover .status (() => (reserve tea "tea" asked; 200))) == [200, 409, 422]
test "as a failure, with a message" :=
  toResult (() => Throw.orFail (error => "status ${error.status}") (() => reserve tea "tea" 50)) == Err "status 422"
```

A block of `let x <- e` steps ([chapter 4](04-functions.md#steps-that-may-find-nothing-let-x---e)) may perform abilities too, in a function whose type allows them. Here a missing value is still `None`, but a tie is a failure:

<!-- snippet: abilities.sw#let-arrow-fail -->
```stitchwort
def theOnly (xs: List a) (message: Text): {Fail} Option a := match xs with
  | [] => None
  | [x] => Some x
  | _ => fail message

def tallest (heights: List (Text, Nat)): {Fail} Option Text :=
  let top <- heights.map .snd |> .maximum
  let name <- heights.filter (.snd == top) |> .map .fst |> theOnly "a tie at ${top}"
  Some name

test "one tallest" := toResult (() => tallest [("ash", 20), ("oak", 25)]) == Ok (Some "oak")
test "none" := toResult (() => tallest []) == Ok None
test "a tie fails" := toResult (() => tallest [("ash", 25), ("oak", 25)]) == Err "a tie at 25"
```

## Searching: `Each`

`Each` runs the rest of a computation once for each element of a list, and collects every result, like nested loops with a filter, or a Scala `for`/`yield`:

<!-- snippet: abilities.sw#each -->
```stitchwort
def triples (n: Nat): List (Nat, Nat, Nat) := Each.collect (() =>
  let a := Each.each (1 ..= n)
  let b := Each.each (a ..= n)
  let c := Each.each (b ..= n)
  Each.require (a * a + b * b == c * c)
  (a, b, c))

test "pythagorean triples" := triples 13 == [(3, 4, 5), (5, 12, 13), (6, 8, 10)]
```

## Parsing: `Parse`

A parser from `Std.Parse` is direct-style code with the `Parse` ability. The ability takes the type of what it reads: a parser of text is `{Parse Char}`, and the combinators work over any `Parse t` (a list of tokens, say). It reads with `nat()`, `char ','` and `text "p="`, and chooses with `oneOf`, `optional` and `many`. A runner gives it the input: `Parse.eachLine` parses each line on its own, `Parse.all` the whole input. Either turns a failure into a `Fail` that names the line and column:

<!-- snippet: abilities.sw#parse -->
```stitchwort
type Box = { x: Nat, y: Nat, z: Nat }

def box(): {Parse Char} Box :=
  let x := nat()
  char ','
  let y := nat()
  char ','
  let z := nat()
  { x, y, z }

def parseBoxes (input: Text): {Fail} List Box := Parse.eachLine input box

test "boxes" :=
  toResult (() => parseBoxes "162,817,812\n57,618,57\n")
    == Ok [{ x = 162, y = 817, z = 812 }, { x = 57, y = 618, z = 57 }]
test "a bad box" :=
  toResult (() => parseBoxes "162,817,812\n57,6x8,57\n") == Err "line 2, column 5: expected ',', got 'x'"
```

A line such as `char ','` is run for what it reads, and its value is dropped. A line that performs nothing can't do anything, so the compiler warns about it (`W-NO-EFFECT`): `char` without its argument, or a parser named without its `()`, as in `box` for `box()`.

A choice always backs up: when one alternative fails, the next starts from the same place, and an error names the furthest point any alternative reached and what was expected there. Where the parser has a message of its own at that point (`Parse.fail`, `Parse.ensure`, `Parse.ensureAt`), the message is given and not what was expected, whichever alternative came first. Input in sections goes through `sections` and `section`. The parsers that read at least one value (`many1`, `sepBy1`, `lines`, `sections`, `section`, `grid`) give a `NonEmptyList`; `.toList` makes it a plain list. A recursive grammar uses `recursive (self => …)`, and a rule must not call `self` before reading something: left recursion can hide behind an earlier alternative and quietly accept less than you meant, so read a repeated part with a loop such as `sepBy1` instead. For operators that group from the left, `Parse.chainLeft operand operator` reads `operand (operator operand)*` and folds it: `operator` is a parser that gives the function joining its two sides, so with `-` giving `(left right => left - right)`, `8-3-2` reads as `(8 - 3) - 2`. Several levels of operators are one `Parse.operators "an operator" levels operand`, where `levels` lists them from the loosest, each with its `associativity` (`LeftAssociative` or `RightAssociative`) and an `operator` that says, for an item, whether it is one of that level's and what it joins: it gives the results and messages of a `chainLeft` per level, but looks at the next item once per operand instead of trying every level.

### Lex, then parse

A grammar with operators and brackets is easier in two passes: a lexer reads the characters into tokens, and a parser reads the tokens. Both are written with the same combinators. A lexer is a `{Parse Char}` parser that gives the tokens, each a `Parse.Located Token`, which keeps where the token was read (`offset` and `length`, in characters). `Parse.lexer blanks token` makes one from a parser of what separates tokens and a parser of one token: it reads the blanks before the first token, between tokens and after the last one. A token parser is a `{Parse (Parse.Located Token)}` parser, and `Parse.tokens` runs the two one after the other:

<!-- snippet: abilities.sw#lex-parse -->
```stitchwort
type Token =
  | Num (value: Nat)
  | Name (text: Text)
  | Plus
  | Times
  | Open
  | Close

type Expr =
  | Lit (value: Nat)
  | Var (name: Text)
  | Add (left: Expr) (right: Expr)
  | Mul (left: Expr) (right: Expr)

def token(): {Parse Char} Token := Parse.oneOf [
  () => Num nat(),
  () => Name (Parse.takeWhile1 "a name" Char.isAsciiLetter),
  () =>
    char '+'
    Plus,
  () =>
    char '*'
    Times,
  () =>
    char '('
    Open,
  () =>
    char ')'
    Close
]

def operandOf (token: Parse.Located Token): Option Expr :=
  token
    |> match some
      | { value = Num value, .. } => Lit value
      | { value = Name name, .. } => Var name

def symbolIs (wanted: Token) (token: Parse.Located Token): Option () := if token.value == wanted then Some () else None

def symbol (what: Text) (wanted: Token): {Parse (Parse.Located Token)} () := Parse.one what (symbolIs wanted)

def expression(): {Parse (Parse.Located Token)} Expr := Parse.recursive (self =>
  let atom := () =>
    Parse.oneOf [
      () => Parse.one "an operand" operandOf,
      () =>
        symbol "'('" Open
        let inner := self()
        symbol "')'" Close
        inner
    ]
  let product := () =>
    Parse.chainLeft atom (() =>
      symbol "'*'" Times
      (left right => Mul left right))
  Parse.chainLeft product (() =>
    symbol "'+'" Plus
    (left right => Add left right)))

def parseExpression (input: Text): {Fail} Expr := Parse.tokens input (() => Parse.lexer Parse.spaces token) expression

test "lex, then parse" :=
  toResult (() => parseExpression "1 + 2 * (x + 3)") == Ok (Add (Lit 1) (Mul (Lit 2) (Add (Var "x") (Lit 3))))
test "spaces around the tokens" := toResult (() => parseExpression " 1 + 2 ") == Ok (Add (Lit 1) (Lit 2))
test "a bad token" :=
  toResult (() => parseExpression "1 + * 2") == Err "line 1, column 5: expected an operand or '(', got '*'"
test "the end of the input" :=
  toResult (() => parseExpression "(1 + 2")
    == Err "line 1, column 7: expected '*', '+' or ')', got the end of the input"
test "a character no token starts with" :=
  toResult (() => parseExpression "1 + ?")
    == Err "line 1, column 5: expected a number, a name, '+', '*', '(', ')' or the end of the line, got '?'"
```

`Parse.one what select` reads the next token if `select` gives a value for it and fails with "expected `what`" if not, so `operandOf` says which tokens are operands and what an operand means. `Parse.span1` is the same for a run of tokens that pass a test (`takeWhile1` for any items). A selector is a named function, with the token's type written, because a record pattern in a lambda (`match some | { value = Num value, .. } => …`) needs to know the type it matches where the lambda is checked, and that type is only known from the parser's signature once the call is done. The rest is as for characters: `oneOf`, `many`, `chainLeft` and `recursive` work on tokens, and so do the `Parse.Reads` and `Parse.Runs` lemmas. A recursive rule that passes something down, such as the layout a nested part is read at, is `Parse.recursiveWith (self argument => …) first`, with `self` taking the argument. A lexer written by hand wraps each token in `Parse.located`, and has to read the blanks after the last token as well as those before each one: `Parse.many` of "spaces, then a token" stops before the spaces that end `"1 + 2 "`, and the parse fails there. A lexer in which every character belongs to some token (spaces and comments included) is `Parse.locatedToEnd lexeme`, where `lexeme` reads one token from the characters left: it keeps no handler per token, so it is about a third faster than `many` of `located` (a lexeme that fails then fails the whole lex). A lexer with something to give besides its tokens, such as the comments after the last one, returns a pair and goes through `Parse.tokensWith`, whose parser takes the second part. `Parse.lastRead start Parse.mark()` is the last item read since `start`. That a text your program writes is read back by such a pair of passes is proved with `Parse.runsTokensLexer` ([an example](10-proofs.md#what-a-printer-writes-reads-back-parseruns)).

Errors are in the source's terms. A failure in the lexer reads as it does for `Parse.all`. A failure in the token parser names the line and column of the token it stopped at, what it expected, and the token as it was written (`got '*'`), or "got the end of the input" when it ran out; `Parse.tokens` works these out from each token's `offset` and `length`, so a token needs no `Show`. To keep the failure itself and map it your own way, run `Parse.run tokens parser`: its `offset` counts tokens.

The rest of the library (`findAll`, `grid`, `Parse.token` (spaces around a parser), `Parse.between` (a parser inside brackets, `Parse.between "[" "]" Parse.nat`), `Parse.ensure`, the `Parse.Reads` lemmas for proving what a parser accepts, and the `Parse.Follows` lemmas for proving that two runs on related inputs, such as a source and the same source without its comments, give related results, for a parser that never backs up) is described by `stitchwort doc` (for instance `stitchwort doc Parse.findAll`), the [parser library note](../proposals/parser-combinators.md) and `examples/accept/parse-basics.sw`.

## A service without a network

`Http` (`import Std (Http)`) has the values of a service that takes requests and gives responses: `Http.Request`, `Http.Response`, `Http.Status` and `Http.ApiError`. It has no sockets in it. A service is a function from a request to a response, and a route table is whatever function you write; here it is a `match` on the method and the path's segments. A file that uses these names often shortens them: `import Std.Http (ApiError, Request, Response, Status)` and `import Std.Http.Method (Get, Post)`.

A request ends in one of three ways. It returns a response: `Http.ok value` is a 200 with `value` as JSON, for any type that converts to JSON. It refuses, with `Http.refuse status code message`, which throws an `ApiError` (`Throw`, above), so the function's row says `Throw ApiError`. Or it fails in a way nobody planned for, with `Fail`. `request.json T` reads the body as a `T` and refuses with a 400 when it isn't one:

<!-- snippet: service.sw#service -->
```stitchwort
def total (numbers: List SafeNat): {Fail} SafeNat :=
  (SafeNat.ofNat (numbers.map .toNat |> .sum)).orFail "the total is too large to send"

def routes (request: Request): {Throw ApiError, Fail} Response := match (request.method, request.path) with
  | (Post, ["totals"]) => Http.ok (total (request.json (List SafeNat)))
  | (Get, ["greetings", name]) =>
    if name.length > 20 then Http.refuse Status.unprocessable "name_too_long" "a name has at most 20 letters"
    Http.ok "hello, ${name}"
  | _ => Http.refuse Status.notFound "no_such_route" "nothing here"
```

`Http.answer routes request` runs one request to its answer, and is what a test calls (`Http.Test.get` reads its address as a server would, and one a server refuses, such as `/greetings//ada`, doesn't compile): it has no `Throw` or `Fail` left in its row, so there is always a response. A refusal becomes its status and a JSON body of `code`, `message` and, when the refusal has any, `details`: the same shape for every refusal. A failure becomes a 500 that doesn't say why; `Http.outcome` gives the reason beside the response, for whoever runs the service to log. `Http.Test.get`, `Http.Test.post` and `Http.Test.postText` build requests, and `response.json T` reads an answer back:

<!-- snippet: service.sw#service-tests -->
```stitchwort
test "a total" := (Http.answer routes (Http.Test.post "/totals" ([1, 2, 3]: List SafeNat))).json SafeNat == Ok 6
test "a greeting" := Http.answer routes (Http.Test.get "/greetings/ada") == Http.ok "hello, ada"
test "each ending has its status" :=
  [
    Http.Test.get "/greetings/ada",
    Http.Test.get "/greetings/a-name-of-far-too-many-letters",
    Http.Test.get "/nowhere",
    Http.Test.postText "/totals" "[1, 2,",
    Http.Test.post "/totals" ([9007199254740991, 1]: List SafeNat)
  ].map
    (request => (Http.answer routes request).status.code)
    == [200, 422, 404, 400, 500]
test "a refusal's body" :=
  (Http.answer routes (Http.Test.get "/nowhere")).body.toText
    == Some "{\"code\":\"no_such_route\",\"message\":\"nothing here\"}"
test "a failure's reason is beside the answer, not in it" :=
  let outcome := Http.outcome routes (Http.Test.post "/totals" ([9007199254740991, 1]: List SafeNat))
  (outcome.failure, outcome.response == Http.Response.failed) == (Some "the total is too large to send", True)
```

A header is set with `response.withHeader "cache-control" "no-store"`, checked when compiled: a name or value that could start a new line doesn't compile, and text made at run time goes through `Http.Header.parse`, which gives `None` for it. In a test, `Http.Test.withHeader request "authorization" "Bearer ${token}"` does that and fails instead.

HTTP itself is in the library as bytes in and bytes out, still with no network. `Http.read bytes` gives a pair: what the bytes hold, and the bytes after it. What they hold is `More` (not a whole request yet), `Complete request close` (a request, and whether the connection closes after its answer) or `Refused refusal` (a status and a reason). The reader is strict: where two programs could disagree about where a request ends (a length given twice, a length beside `Transfer-Encoding`, a line that ends without a carriage return, a folded header, no `Host`) it refuses the request instead of choosing a reading. The path arrives cut at its slashes and then percent-decoded, so `%2F` is a slash inside one segment. An address has one spelling: `/shelves//3`, a `.` or `..` segment, and an escape of a character that needs none (`%61` for `a`) are refused with 400, and `/shelves/` is another address than `/shelves`, so a rule about an address can't be passed by writing it another way. `Http.Limits` sets the sizes allowed, 1 MiB of body unless you say otherwise: `Http.read bytes (limits := { body = 4096 })`. A connection's reader is a value, `Http.Reader.start`, that is fed with `reader.feed bytes` and asked with `reader.next`. It gives the requests `Http.read` would, and keeps its place, so a client that sends a byte at a time costs a byte's work each time. That is proved, not only tested: fed the bytes in any pieces and asked after each, its answers are `Http.read`'s of the bytes so far (`Http.Reader.readingsAgree`), so however the bytes were cut up on the way makes no difference to it. Once it has refused a request, or read one that asks for the connection to close, it reads nothing more (`reader.isClosed`).

`response.toBytes (method := request.method) (close := close)` writes a response; both arguments must be given. The length it writes is counted from the body, a response to `HEAD` gets the length without the body, and a 204 gets neither. `Http.Test.overBytes respond bytes` does all three steps for every request in `bytes`, as a server would on one connection:

<!-- snippet: service.sw#service-bytes -->
```stitchwort
test "the same service, through its bytes" :=
  (Http.Test.overBytes (Http.answer routes) "GET /greetings/ada HTTP/1.1\r\nHost: example.com\r\n\r\n".utf8).toText
    == Some "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 12\r\n\r\n\"hello, ada\""
test "a request with two lengths is refused" :=
  match (Http.read
      "POST /totals HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\nContent-Length: 7\r\n\r\n[1,2]".utf8).fst with
    | Refused refusal => refusal.status.code == 400
    | _ => False
```

Listening on a port is `Http.serve`, after the routes below.

## Routes

A `match` is a route table that can only be run. `Http.Routes` is one that can also be read: a list of routes, each a method, a path and a handler. From the list the library answers 405 with the methods an address does take, prints the service's listing, and checks that no route hides another. A `Get` route answers `HEAD` too: the handler runs as for a `GET` (the request it sees says `Head`), and the server sends the same status and headers, with the body's length and no body. A route written for `Head` at the same address is used instead, wherever it is in the list, and a 405's `allow` names `HEAD` beside `GET`. Shorten the names with `import Std.Http (Hole, Path, Route)`.

A path is built with pipes. `Path.from "shelves"` starts one, `.at` adds a fixed segment, `.hole` a segment read as a value, `.query` a query parameter that may be absent, and `.body T` the request's JSON body, last. The path's type says what its holes hold, in order: `Path Nat`, `Path (Shelf, Nat)`. A `Hole` says how a segment is read and printed: `Hole.nat "place"` (a number as it is normally written: `7`, never `07`), `Hole.text "title"`, `Hole.bool "available"` (`true` or `false`), `Hole.date "day"` (a `Date`: `2026-12-24`), `Hole.instant "from"` (an `Instant`, in UTC: `2026-12-24T14:08:01Z`), and for a type of your own `.as` (a wrapper) or `.refine` (only some values). Each reads only the spelling it prints, so that an address is written one way. A moment therefore has no offset and no fraction that is 0, and JavaScript's `toISOString` always writes one (`.000Z`); `(Hole.text "from").refine "Instant" Instant.read Instant.text` takes every spelling. A search form left empty sends `?title=`: for `Hole.text` that is `Some ""`, not `None`, and for a number it is a 400. `Route.on method path handler` gives the handler exactly what the path holds, so a second hole is a pair; a path with no holes takes `Route.fixed` and a handler of `()`. A handler that wants the request itself asks for it with `|> .request` on the route's path, and gets it as one more value.

<!-- snippet: routes.sw#routes -->
```stitchwort
type Shelf = new Nat

def Shelf.hole: Hole Shelf := (Hole.nat "shelf").as "Shelf" Shelf .value

def Paths.book: Path (Shelf, Nat) := Path.from "shelves" |> .hole Shelf.hole |> .at "books" |> .hole (Hole.nat "place")

def Paths.search: Path (Option Text) := Path.from "books" |> .query (Hole.text "title")

def book (shelf: Shelf) (place: Nat): {Throw ApiError} Text :=
  if place > 40 then Http.refuse Status.notFound "no_such_book" "a shelf holds 40 books"
  "book ${place} on shelf ${shelf.value}"

def routes: Http.Routes e := [
  Route.on Get Paths.book ((shelf, place) => Http.ok (book shelf place)),
  Route.on Get Paths.search (title => Http.ok "looking for ${title.getOrElse "anything"}"),
  Route.on Post (Path.from "totals" |> .body (List SafeNat)) (numbers => Http.ok "${numbers.length} numbers"),
  Route.fixed Get (Path.from "shelves" |> .at "count") (() => Http.ok "12 shelves")
]
```

`Http.Routes e` is a list whose handlers may refuse (`Throw ApiError`) and fail; `e` is whatever else they perform, left open here. `routes.respond` is the function `Http.answer` and a server take, and `routes.answer request` is short for `Http.answer routes.respond request`. Routes are tried in order, and the first whose method and address fit answers. An address no route has is a 404 (`no_such_route`), a segment a hole doesn't read is not that route's address, an address whose routes take other methods is a 405 (`method_not_allowed`, with an `allow` header), and a query or body that doesn't read is a 400 (`bad_query`, `bad_body`). All four are thrown `ApiError`s, so every refusal has the one body. `routes.describe` is the listing, and `path.link` prints an address from the same path that reads it, percent-encoded, so a link can't drift from its route. (A text hole can't hold the empty text, `.` or `..`, which have no address; `path.address` is `path.link` as an `Option`, `None` for those. `Http.Request.to Get Paths.book (shelf, place)` is the whole request a route on the path answers, also an `Option`, with a `.body` hole's value as its JSON body; in a test, `Http.Test.to` is the same and fails the test where there is no address, so a test can ask for an address it worked out.)

<!-- snippet: routes.sw#routes-tests -->
```stitchwort
test "a book" := Http.answer routes.respond (Http.Test.get "/shelves/3/books/7") == Http.ok "book 7 on shelf 3"
test "each ending has its status" :=
  [
    Http.Test.get "/books?title=emma",
    Http.Test.get "/shelves/3/books/70",
    Http.Test.get "/shelves/three/books/7",
    Http.Test.get "/totals",
    Http.Test.postText "/totals" "[1, 2,"
  ].map
    (request => (Http.answer routes.respond request).status.code)
    == [200, 404, 404, 405, 400]
test "a 405 says what the address takes" :=
  (Http.answer routes.respond (Http.Test.get "/totals")).headers.get "allow" == Some "POST"
test "the listing" :=
  routes.describe
    == ["GET /shelves/{shelf: Shelf}/books/{place: Nat}", "GET /books ?title: Text", "POST /totals body: JSON",
      "GET /shelves/count"]
test "links come from the same paths" :=
  [Paths.book.link (Shelf 3, 7), Paths.search.link (Some "war & peace")]
    == ["/shelves/3/books/7", "/books?title=war%20%26%20peace"]
test "and requests, for holes known only when the test runs" :=
  [3, 4].map (shelf => Http.answer routes.respond (Http.Test.to Get Paths.book (Shelf shelf, 7)))
    == [Http.ok "book 7 on shelf 3", Http.ok "book 7 on shelf 4"]
```

`routes.respond` compiles only if every route can answer: it asks for a proof that `Http.Routes.hidden routes = []`, which the compiler finds by computing. A route is hidden when an earlier one of the same method takes every address it takes, as `/users/me` is after `/users/{user: Text}`; `/shelves/count` after `/shelves/{shelf: Shelf}` would be fine, since `count` isn't a number. The error where the list is served says so and names the hidden route and the one hiding it, in a note. Stating it as a theorem checks it where the list is written, before anything serves it:

<!-- snippet: routes.sw#routes-hidden -->
```stitchwort
theorem nothingHidden: Http.Routes.hidden (routes: Http.Routes e) = [] := byComputing
```

`routes.under "admin"` puts a list's routes under a first segment, and `[..publicRoutes, ..adminRoutes.under "admin"]` joins lists.

`Http.serve` runs the routes as a server, and is the whole of `main`:

<!-- snippet: routes.sw#routes-main -->
```stitchwort
def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes
```

It listens, then takes one connection at a time: reads one request (its first byte within 5 seconds, `settings.firstByteTime`, after which a connection that has said nothing is closed without an answer, and the whole request within 30, `settings.requestTime`), answers it as `Http.answer` does, and closes the connection, in stages so that the answer isn't lost: it stops sending, drops what the client still sends for up to a second, then closes. It asks for the same proof as `routes.respond`, that no route is hidden. Nothing a client does stops it: a request that isn't read gets its refusal, a client that goes quiet part-way a 408, and one that hangs up is closed. It prints `listening on 127.0.0.1:8080` when it starts and one line for each 500, with the failure's reason, which the client is never sent (the path in it is percent-encoded). `Fail` is in `main`'s row because a port that can't be listened on is a failure at the start; `Partial` because the loop has no end of its own. It stops when the program is told to: on SIGTERM (what `docker stop` and `kill` send) or Ctrl-C it takes no more connections, finishes the request it has, prints `stopped`, and `Http.serve` returns, so `main` ends with status 0 and everything it printed written out. It has 8 seconds for that (`settings.stopTime`); after them, or on a second signal, the program is ended at once, as any other program is by the first (status 143 for SIGTERM). A client can't use those seconds up: from when the stop is seen, a request still arriving and an answer the client is slow to take have half of them between them. A handler can, and then the program's last line, on the error stream, names the route it was in: `asked to stop 8s ago, and still answering GET /zones/{id: Nat}: ended`. It listens on this machine only; `Http.serve (port := 8080) routes (reach := Net.Interface.Everywhere)` listens on every address, which a container needs. The sockets under it are `Net`'s ([the network](#the-network)), so it serves under `stitchwort run`, `--native` and in a built executable, on Linux and macOS, and not under `--js` or in the playground.

## `IO` and `main`

`IO`'s main operations are `IO.print` (writes a line), `IO.readLine()` (the next line, or `None` at the end of the input) and `IO.readAll()` (the rest of the input). `IO.readAllLines()` is the input as a list of lines. `IO.args()` gives the program's arguments (those after `--` in `stitchwort run Main.main -- a b`), `IO.randomSeed()` a fresh number each run, `IO.printError` writes a line on standard error (for a warning that shouldn't mix with the output; `IO.simulate` drops it), and a few lower-level operations (`write`, `console`, `keysMode`, `readBytes`) are for programs that drive a terminal ([syntax.md, IO](../syntax.md#io)).

`main` has the type `{IO} ()`, and may also be `{IO, Fail} ()`: a failure that reaches the top is printed to standard error as `error: …`, after whatever was printed before it, and the exit status is 1. The shop from [chapter 6](06-namespaces-and-library.md), on an order it can't parse:

<!-- output: run --project project Shop.Report.main < project/bad-orders.txt -->
```text
error: expected a quantity, got 'two'
```

`main` can also be `Partial` ([chapter 7](07-recursion.md)), and it can be both `Fail` and `Partial`. This loop reads numbers until the end of its input and fails on a line that isn't one:

<!-- snippet: sum-lines.sw@sumLines,main -->
```stitchwort
def sumLines (total: Nat): {IO, Fail, Partial} Nat := match IO.readLine() with
  | None => total
  | Some line =>
    let number := line.toNatOrFail
    IO.print "total so far ${total + number}"
    sumLines (total + number)

def main(): {IO, Fail, Partial} () := IO.print "sum ${sumLines 0}"
```

<!-- output: run sum-lines.sw < sum-lines.input -->
```text
total so far 1
total so far 3
error: expected a whole number, got 'x'
```

A handler can go round partial code, and its result is then partial too: `Fail.toResult (() => sumLines 0)` catches the failure, and its type is `{IO, Partial} Result Nat Text`, because the handler finishes only if the loop does. So a handler can't make a loop count as finishing: a function whose type doesn't say `Partial`, or a theorem, still can't use the result (`E-PARTIAL`). The same goes for a handler of your own, written once for every row as `prog: () → {Ask | e} a` with the result `{e} a`: it's partial exactly when `e` is, and so are the local helpers in it that call something in `e`.

To test code that performs `IO`, handle it: `IO.simulate` runs a computation against a list of input lines and returns what it printed ([chapter 9](09-testing.md)).

### The clock and the environment

The time and the program's environment variables are abilities of their own, `Clock` and `Env`, so a function's row says that it reads them, and a test decides what they say. `Clock.now ()` gives an `Instant`, a moment, and `Env.get name` an `Option Text`, with `Env.getOr name fallback` for a default. `main` puts the real ones on with `Clock.real` and `Env.real`; a test uses `Clock.fixed` (or `Clock.ticking`, which moves on at each reading) and `Env.fixed`:

<!-- snippet: clock.sw -->
```stitchwort
-- Chapter 8: the clock and the environment, real in `main` and fixed in a test.
import Std (Clock, Date, Env, IO, Instant)

def greeting (): {Clock, Env} Text := "Hello, ${Env.getOr "USER" "stranger"}, it is ${Clock.now ()}"

test "greets by name, at a known time" :=
  let teatime := Instant.at (Date.of 2026 12 24) 16 0 0
  Clock.fixed teatime (() => Env.fixed [("USER", "Ada")] greeting) == "Hello, Ada, it is 2026-12-24T16:00:00Z"

def main(): {IO} () := Clock.real (() => Env.real (() => IO.print (greeting ())))
```

In the playground there is no environment, so every variable reads as not set.

An `Instant` shows as its text in UTC, `2026-12-24T16:00:00Z` (the form is RFC 3339's, which other programs read), and `Instant.read` reads such a text back, as an `Option`. `instant.date` is the day it falls on, a `Date` (`date.year`, `date.weekday`, `date.addDays 7`), and `instant.hour`, `minute` and `second` the time of day, all in UTC: the library has no time zones. `instant.plus (Duration.ofSeconds 3600)` is an hour later, `later.since earlier` is the `Duration` between two moments, and `<` says which comes first.

`Clock.now` is the time of day, which the machine's owner can set, so it may jump either way. To measure how long something took, or whether a time limit has passed, take two readings of `Clock.elapsed ()`, a `Duration` that only goes forward. `Clock.pause (Duration.ofMillis 200)` waits (under `--js`, whole milliseconds, rounded up). Under `Clock.fixed` and `Clock.ticking` a pause returns at once and moves `elapsed` on by its length, so a test of code that waits takes no time. The playground can't wait: there `Clock.pause` stops the run with "this runner can't perform `clock.pause`, which waits for a length of time".

### The network

`Net` is the ability for listening on a port and talking to whoever calls, and for calling others (`Net.connect`, below). `Net.listen (interface, port)` starts listening (`Net.Interface.Loopback` for this machine only, `Everywhere` for every address; port 0 lets the system choose, and the answer says which), `Net.accept listener` waits for the next caller and gives a `Socket`, `Net.receive (socket, limit)` gives the bytes that have arrived, `Net.send (socket, pieces, limit)` sends a list of `Bytes`, and `Net.close` and `Net.stopListening` give things back. Each of the first four answers a `Result` whose error is a `Net.Error`. The addresses are IPv4 only, so a caller who uses `::1` isn't heard.

A `receive` answers `Arrived bytes` with whatever has come so far, at most 64 KiB, and never waits for a whole message; `Closed` when the caller has hung up; and `TimedOut` when nothing came within the limit. Both `receive` and `send` take a `Duration` (`Duration.ofSeconds 5`, `ofMillis`, `ofMicros`), so one caller who goes quiet can't hold up a server. A program may have 1,024 listeners and sockets open at once, and any it leaves open are closed when it ends. A socket that has been closed is `Stale` in every operation. A limit of zero doesn't wait at all; it isn't "no limit".

`Net.send` doesn't look at what arrives. When the other side may answer before it has taken everything, as a server does that refuses a long request from its start, use `Net.sendWatching (socket, pieces, limit)`: where `send` would wait, it also stops once there is something to receive. It answers `Ok Net.Sent.Whole`, or `Ok (Net.Sent.Part taken)` with the number of bytes that went, so that the program can receive and then send the rest, or not.

`Net.close` hangs up at once. If the caller has sent bytes the program hasn't received, that can cost the caller the answer just sent, so a server that answers and hangs up calls `Net.finishSending socket` first: it says no more will be sent, the caller sees the end of the answer, and the program goes on receiving until `Closed` (or a time limit), then closes.

`main` puts the real network on with `Net.real`; a test uses `Net.scripted`, which takes what each caller says, in order, and gives back what each one heard, so the loop is tested with no socket and no waiting. A scripted caller with nothing left to say is silent, and when no caller is left `accept` answers `Stopping`, which ends the loop. A network cuts what a caller says wherever it likes, so test a reader with `Net.Step.inPieces 1 bytes` (the same bytes, one at a time) as well as with the whole; and check each caller's `reset` afterwards, which is `True` if the program closed it with bytes still unsaid, when a real caller can lose its answer:

<!-- snippet: net.sw -->
```stitchwort
-- Chapter 8: an echo server, on the real network in `main` and against scripted callers in a test.
import Std (Bytes, Duration, IO, Listener, Net, Socket)
import Std.Net.Received (Arrived)
import Std.Net.Step (HangsUp, Says)

-- Sends back what arrives, for at most `turns` pieces, then hangs up.
def echo (socket: Socket): (turns: Nat) → {Net} ()
  | 0 => Net.close socket
  | Succ turns =>
    match Net.receive (socket, Duration.ofSeconds 5) with
      | Ok (Arrived bytes) =>
        match Net.send (socket, [bytes], Duration.ofSeconds 5) with
          | Ok _ => echo socket turns
          | Err _ => Net.close socket
      | _ => Net.close socket

-- One caller at a time, for `callers` of them, or until `accept` fails.
def serve (listener: Listener): (callers: Nat) → {Net} ()
  | 0 => Net.stopListening listener
  | Succ callers =>
    match Net.accept listener with
      | Ok socket =>
        echo socket 100
        serve listener callers
      | Err _ => Net.stopListening listener

test "each caller hears what it said, and is hung up on" :=
  let callers :=
    (Net.scripted [[Says "hello".utf8, Says " there".utf8, HangsUp], [Says "quiet after this".utf8]] (() =>
      serve (Listener.fromNumber 0) 5)).snd
  callers.map .heard == ["hello there", "quiet after this"] && callers.all (caller => !caller.open)

def main(): {IO} () := Net.real (() =>
  match Net.listen (Net.Interface.Loopback, 0) with
    | Ok listening =>
      IO.print "listening on ${listening.port}"
      serve listening.listener 3
    | Err _ => IO.print "can't listen")
```

A client makes the connection itself: `Net.connect ({ host = "db.internal", port = 5432 }, Duration.ofSeconds 5)` gives a `Socket` like one from `accept`, or says why not. The host is a name, which the system looks up as it does for every program, or an address (`"127.0.0.1"`, `"::1"`). The system's lookup also reads the old short forms of an address as addresses, so `"127.1"` and `"2130706433"` are 127.0.0.1, not names. The one limit covers everything, finding the name included, and a name with several addresses has each tried in turn within it, each given an even share of the time that is left (at least two seconds, while there is that much), so one address that never answers can't use up the others' time. A port over 65535 is `Other`. `Net.real` is the network that can do this; `Http.serve` runs on `Net.listenOnly`, which is the same without `connect`, so `stitchwort audit` shows a service that only answers as unable to call out. A service that does call out puts `Net.real` on in `main` and connects from the handler of an ability of its own, round the server. A route's handler may connect by itself too, with `Net` in its row, and does so on that `Net.real`; without one, `main` doesn't compile. Three errors are connect's own: `NoSuchName` (the system found no address for the name), `Refused` (the machine is there and nothing listens on that port) and `TimedOut` (no connection in the time allowed; at once, for a limit of zero). Whichever it is, nothing is left open.

To test a client, whose peer must hear before it answers, `Net.expecting` takes what each connection should hear and what to say to it, as `[[Net.Exchange.text "PING\n" "PONG\n"]]`, however the program's writes are cut, and gives back where the program said something else, to compare with `[]`. A peer that decides for itself is a function from the bytes heard so far to its steps, given to `Net.answering`: it can stay silent (`[]`), answer in pieces (`Net.Step.inPieces`) or hang up early (`HangsUp`). Under any of the scripted networks a `connect` reaches the next peer, whatever address it names (each `Net.Caller`'s `connectedTo` says which, for the test to check), and is `Refused` when none is left; `Net.scriptedWith`'s `connect` field makes the first ones fail as you say:

<!-- snippet: net-client.sw -->
```stitchwort
-- Chapter 8: a client that connects, asks and hears the answer, on the real network in `main` and against a scripted peer in a test.
import Std (Bytes, Duration, IO, Net, Socket)
import Std.Net.Received (Arrived)

def limit: Duration := Duration.ofSeconds 5

-- Receives until a whole line has come, for at most `turns` pieces.
def line (socket: Socket) (sofar: Bytes): (turns: Nat) → {Net} Option Text
  | 0 => None
  | Succ turns =>
    match Net.receive (socket, limit) with
      | Ok (Arrived bytes) =>
        let all := sofar.append bytes
        match all.toTextLossy.stripSuffix "\n" with
          | Some whole => Some whole
          | None => line socket all turns
      | _ => None

-- Asks the time service on this machine for the time.
def ask (): {Net} Result (Option Text) Net.Error := match Net.connect ({ host = "localhost", port = 3700 }, limit) with
  | Err error => Err error
  | Ok socket =>
    let _ := Net.send (socket, ["TIME\n".utf8], limit)
    let answer := line socket Bytes.empty 10
    Net.close socket
    Ok answer

test "asks, and hears the answer however it is cut" :=
  Net.expecting [[{ hears = "TIME\n".utf8, does = Net.Step.inPieces 3 "12:30\n".utf8 }]] ask == (Ok (Some "12:30"), [])
test "a service that is down is an error to handle" := (Net.scripted [] ask).fst == Err Net.Error.Refused

def main(): {IO} () := Net.real (() =>
  match ask () with
    | Ok (Some time) => IO.print time
    | Ok None => IO.print "no answer"
    | Err Net.Error.NoSuchName => IO.print "no such machine"
    | Err Net.Error.Refused => IO.print "the service is down"
    | Err Net.Error.TimedOut => IO.print "no connection in five seconds"
    | Err _ => IO.print "can't connect")
```

`Net.scriptedWith` does the same with failures: a `listen` or `send` that answers an error, or `accept`s or `connect`s that fail before a caller gets through, or (`stopAfter`) the program asked to stop while it serves a caller. No time passes in either, so a silent caller times out at every `receive`. A loop that keeps a limit on a whole request, by reading `Clock.elapsed`, is tested with `Net.scriptedTimed` inside `Clock.fixed`: there each `receive` moves the clock on by as long as it waited, and a caller's `Waits length` step is a silence of that length, so a caller who says a byte every two seconds runs into a three-second limit.

A signal that ends a program ends it at once. A server that calls `Net.stopCleanly (within := Duration.ofSeconds 8)` first is asked instead: from the first SIGTERM or Ctrl-C every `accept` answers `Err Stopping`, so a loop that leaves on `Stopping`, as `serve` above does, finishes the caller it has and returns. If the program is still running when the time is up, or a second signal comes, it is ended as before. A loop in the middle of a conversation asks `Net.askedToStop ()`, which answers at once. A `send` under way goes on, but not past the 8 seconds: it answers `TooSlow` then, if its own limit isn't sooner, so a caller who has stopped reading doesn't keep the server from returning. In a test, `Net.scriptedTimed` with `stopAt` and `stopWithin` asks at a moment on the clock and gives the time allowed. `Http.serve` does all this itself: once asked, a request still arriving gets a quarter of the stop time to finish, then a 408, so a slow client doesn't keep the service from ending with status 0. `stitchwort run`, `--native` and a built executable have sockets, on Linux and macOS; under `--js` a program that reaches `Net.real` or `Net.listenOnly` is refused before it runs (`E-JS-HOST`, which lists the socket operations it reaches, `net.connect` among them for `Net.real`), and in the playground it stops at its first one with "this runner can't perform `net.listen`" (or `net.connect`). A signal ends a program that is waiting in `connect` at once. One that has asked for a clean stop goes on with a `connect`, which the caller it has may need, but as with a `send` not past the 8 seconds: the connect answers `TimedOut` then, if its own limit isn't sooner. (While the system is still looking up the machine's name it can't be told: a lookup under way at the signal goes on to the connect's own limit.) The loops above count their turns so that the test can call them; a server that runs until it is stopped is `Partial` ([chapter 7](07-recursion.md)).

### A database

`Postgres` talks to a PostgreSQL server over `Net`. Nothing in it fails with `Fail`: every operation answers a value that says how it went, and gives back the connection as it then is, which is the one to use next. `Postgres.connect { address = { host = "db.internal", port = 5432 }, user = "desk", database = "desk" }` connects and signs in; `connection.ask { text = "select who from seats where id = $1", values = [Some "1"] }` sends one statement, its values apart from its text so that no value is ever read as SQL, and answers the rows as the texts the server sent; `connection.close` says goodbye. A statement the server refuses is `Err (StatementRefused error)`, with the SQLSTATE in `error.code`, and the connection is still good. A server that hangs up, says nothing for longer than the settings' `replyWithin` (30 seconds unless you say; `probeEvery` waits for as long as the connection lives instead), or breaks the protocol has its connection closed there and then (`Err (Lost why)`), and every later use says `Closed`. A failure's `describe` is safe to log: codes and names, and never a value or a row.

A transaction is a function of what it may do, which is to ask the database and to refuse:

<!-- snippet: postgres.sw -->
```stitchwort
-- Chapter 8: a transaction on a PostgreSQL connection, as a function that asks the database and may refuse.
import Std (Clock, Net, Postgres, Throw)
import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)

def lastSeat (who: Text) (): {Postgres.Asking, Throw Text} Nat :=
  let taken := (Postgres.Asking.ask { text = "select who from seats" }).rows.length
  if 1 ≤ taken then Throw.throw "no seats left"
  let _ := Postgres.Asking.ask { text = "insert into seats (who) values ($1)", values = [Some who] }
  taken + 1

def book (connection: Postgres.Connection): {Net, Clock} Text :=
  match (connection.transaction (tries := 3) (lastSeat "ada")).fst with
    | Saved seat => "seat ${seat}"
    | Declined why => why
    | NotSaved why => "not booked: ${why.describe}"
    | NobodyKnows _ => "nobody knows whether the seat was booked"
```

`lastSeat` can't print, read the clock or call another service: its row has no ability for it. That is what lets `transaction` run it more than once. The transaction is serializable, so the server may take it back when another transaction is in its way (at any statement, or at `COMMIT`), and `transaction` then runs the body again from its beginning, up to `tries` times; the body reads the database afresh, and may decide differently. A unique or an exclusion constraint's error may be for a row that somebody else has just saved and this run can't see, so after one of those the body runs again too, twice at most. So a body can be read as if it ran alone. `Saved` carries the value of the run that was committed, and `Declined` what the body threw: its writes are taken back, and the refusal counts only once the server has agreed that what the body read was true. `NotSaved` says nothing was saved and why. `NobodyKnows` is the one unhappy answer nothing can improve: the connection was lost after `COMMIT` was sent and before its answer, and the transaction is not run again, since it may have been saved.

With `signIn = Password secret` the client signs in by SCRAM-SHA-256: the password is never sent, and the server must prove that it knows it too, so a server that lets the client in without asking, or asks for the password itself, is refused (`SignInAbandoned why`). That needs a nonce nobody can guess, so `Postgres.connect`'s row is `{Net, Clock, Entropy}`, and `main` puts the system's randomness on with `Entropy.system` (a test, `Entropy.predictable 0`). The password itself is sent only if the settings say `signIn = PasswordSentInTheClear secret`, which is right on a link nobody else can read. There is no encrypted link yet: SCRAM keeps the password from a listener, but statements and rows cross in the clear, and somebody on the path can read and change them. A password must be ASCII for now. The server names how many times over the password is hashed, and the settings refuse a count under `scramRoundsAtLeast` (4,096, PostgreSQL's default: fewer makes a recorded sign-in cheap to guess from) or over `scramRoundsAtMost` (1,000,000, about a second's work). A test puts a scripted server in the real one's place with `Net.expecting` (std/Postgres/ConnectionTests.sw has many).

## Files

`Files` is the ability for the disk, separate from `IO`: a function whose row says only `{Files}` can read and write files and nothing else (it can't print), and its handler decides which files: a pretend disk in a test, the real one in `main`. `{IO}` promises nothing of the kind: it means everything outside the program, the disk included. It has four operations, each on a whole file or one folder, and each returns a `Result`, so a missing file is a value to handle rather than a crash:

- `Files.read path` gives the file's text (`NotText` if its bytes aren't UTF-8). A byte order mark, which some editors write at the start of a file, stays in the text as its first character, `'\u{FEFF}'`; `(text.stripPrefix "\u{FEFF}").getOr text` is the text without it. It reads ordinary files only: a pipe or a device is an `OtherError` at once, so use `IO.readAll`, not `/dev/stdin`, for standard input;
- `Files.write (path, text)` replaces the file whole, or creates it, but never creates a folder. The text goes to a temporary file that is then renamed over the old one, so a program stopped halfway never leaves a half-written file;
- `Files.list path` gives a folder's entries (`Entry`: a `name` and a `kind`, `File`, `Folder` or `Other`), sorted by name;
- `Files.info path` gives a `FileInfo`: the `kind` and the `size` in bytes.

A `Path` is a small record of its parts, not a bare `Text`: `"notes/today.txt".toPath` (or `Path.parse`) makes one, `folder.child "today.txt"` puts a name inside a folder (and `folder.childPath other` a relative path), and `path.name`, `path.parent`, `path.extension` and `path.show` take it apart. `/` separates parts on every system, and a path that doesn't start with `/` is relative to the folder the program was started in. A failure is a `FileError`: `NotFound`, `NotPermitted`, `NotAFile` (a folder where a file was wanted), `NotAFolder` (a file where a folder was wanted), `NotText`, or `OtherError` with the system's own message. Each holds its path, and `${error}` says what went wrong for people.

`main` can't leave `Files` in its row: it wraps its body in `Files.onDisk`, the handler that performs the operations on the real disk, with your permissions, as a program in any other language would. What is left is `IO`, so the body may print too. It works the same under `--js`, with Node. This one counts the lines of the files it's given:

<!-- snippet: files.sw#count -->
```stitchwort
def lineCount (path: Path): {Files} Result Nat FileError := Files.read path |> .map (text => text.lines.length)

def main(): {IO} () := Files.onDisk (() =>
  IO.args().forEach (name =>
    match lineCount name.toPath with
      | Ok count => IO.print "${name}: ${count} lines"
      | Err error => IO.printError "${error}"))
```

<!-- output: run files.sw -- hello.input missing.txt -->
```text
hello.input: 2 lines
missing.txt: no such file or folder
```

Checking, testing and the editor never touch the disk: they treat `Files` as data, as they do `IO`, so checking someone else's project is safe whatever it says. To test file code, run it on a pretend disk: `Files.simulate disk prog` runs `prog` against a `Disk` held in memory (`Disk.fromList` of paths and texts, with the folders they're in; `Disk.empty`), and gives the disk afterwards with the result. Here a tool tidies a file in place, and the tests check what it did to the disk:

<!-- snippet: files.sw#tidy -->
```stitchwort
-- Each line without the spaces at its ends; written back only if that
-- changes anything. `Ok True` if it did.
def tidy (path: Path): {Files} Result Bool FileError := match Files.read path with
  | Err error => Err error
  | Ok text =>
    let tidied := text.lines.map (line => line.trim) |> .joinWith "\n"
    if tidied == text then Ok False else Files.write (path, tidied) |> .map (done => True)

def notes: Path := "docs".toPath.child "notes.txt"

test "tidy rewrites an untidy file" :=
  let (disk, changed) := Files.simulate (Disk.fromList [(notes, " a \nb")]) (() => tidy notes)
  changed == Ok True ∧ disk.read notes == Ok "a\nb"

test "tidy leaves a tidy file alone" :=
  let tidyDisk := Disk.fromList [(notes, "a\nb")]
  Files.simulate tidyDisk (() => tidy notes) == (tidyDisk, Ok False)

test "tidy of a missing file" := (Files.simulate Disk.empty (() => tidy notes)).snd == Err (NotFound notes)
```

The pretend disk is ordinary data, so proofs are about it too: the library's laws (`Files.simulateRead`, `Files.simulateWriteOk` and the rest) say what each operation does to a `Disk`, by computing. To see which operations a program made, wrap it in `Files.tracing`, which passes each one on and gives the list of them (`Reads path`, `Writes path`, `Lists path`, `Infos path`) with the result: `Files.simulate disk (() => Files.tracing prog)`. A test of a program that uses both abilities nests the handlers: `IO.simulate input (() => Files.simulate disk prog)`.

## How it runs

Before the kernel sees a program, a computation with abilities is translated into ordinary data: a tree of operations, each with the rest of the computation as a function ([core.md, Abilities](../core.md#abilities)). A handler is a fold over that tree, so the kernel's usual termination check is what shows that handlers finish. A use of an effect-polymorphic function with a pure callback is plain pure code. A pure function stays pure: a handler used inside it doesn't show in its type, so `collectLog` can be called from a test.

More: [syntax.md, Abilities](../syntax.md#abilities), [`Abort`](../syntax.md#abort), [`Fail` and `Result`](../syntax.md#fail-and-result), [`Each`](../syntax.md#each), [`Files`](../syntax.md#files), and the design notes [file-io-and-text.md](../proposals/file-io-and-text.md), [abilities.md](../proposals/abilities.md), [effect-polymorphism.md](../proposals/effect-polymorphism.md), [errors.md](../proposals/errors.md) and [parser-combinators.md](../proposals/parser-combinators.md).
