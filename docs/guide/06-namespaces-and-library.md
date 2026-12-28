# 6. Namespaces, projects and the library

## Namespaces and imports

Names live in namespaces. The standard library's root is `Std`, and each type has a namespace of its own holding its constructors and the functions about it: `List.map`, `Text.split`, `Shape.area`.

A small set of names is always in scope (the **prelude**): the basic types (`Nat`, `Int`, `Bool`, `Char`, `Text`, `List`, `Option`, `Result`, `Ordering`, tuples and `()`), their constructors, the interfaces behind the operators, `IO` and its operations, and `not`. The rest of a library namespace needs an import, and the error says which:

<!-- snippet: errors/import.sw -->
```stitchwort
def numbers (line: Text): List Nat := line.split ',' |> .filterMap Text.toNat
```

<!-- output: check errors/import.sw -->
```text
[E-UNKNOWN-NAME] Error: unknown name `Text.toNat`
   ╭─[ errors/import.sw:1:68 ]
   │
 1 │ def numbers (line: Text): List Nat := line.split ',' |> .filterMap Text.toNat
   │                                                                    ─────┬────
   │                                                                         ╰────── not in scope
   │
   │ Note 1: `Text.toNat` needs `import Std (Text)`, or write it in full: `Std.Text.toNat`
   │
   │ Note 2: the prelude's `Text` comes with its own constructors, fields and operations; the functions and theorems in its namespace need the import
───╯
try: add `import Std (Text)`
1 error: in `numbers`
```

`import Std (List, Text)` at the top of a file makes `List.…` and `Text.…` usable. Some things need no import:

- **Dot notation and pipes.** In `line.split ','` the value's type picks the namespace, so `Text.split` is found without an import. Most code is written this way.
- **Full names.** `Std.Text.toNat` always works.
- **Syntax.** `+`, `==`, `++`, `if`, literals and `${…}` always mean the library's.

`import N (a, b)` brings particular names into scope: `import Std.Fail (fail, need)` lets you write `fail` for `Fail.fail`. A constructor may be named too: beside its type, `import Turns (Move, Clockwise)`, it adds nothing, since importing the type already brings its constructors; alone, `import Turns (Counterclockwise)`, it imports just that constructor, and neither the type nor the type's other constructors. `import N (..)` brings every name declared directly in `N`, at a lower priority than the file's own names and named imports. Types outside the prelude, such as `Either`, `Map`, `Set`, `Bag`, `BiMap`, `Rat`, `Vec`, `Array`, `Float`, `Date` and `Instant`, need an import even for the type's name.

A short name means, first found: a local variable, the file's own declaration, a name imported by name, a name from an `(..)` import, the prelude. So a file can declare its own `length` or `Option` without a clash. "The file's own declaration" means anything its namespace declares, in whichever file: a `closerAhead` in a sibling file beats the one `import Lib (..)` brings, and no warning goes with it. A type mismatch on such a name says which name hid which. Since a namespace's declarations can come in any order, a `def helper` added at the end of a file changes what an unchanged `twice` above it calls, if `twice` used the `helper` an `(..)` import brought; an error in anything that uses `twice`, such as a theorem about it that no longer holds, ends with a note saying that `twice` uses `helper`, which hides `Lib.helper`. Two declarations of one name in a namespace, in any files, are an error at the second one (`E-DUPLICATE`) and nowhere else; a definition named like a constructor of a type in the same namespace is too, since a short name can't mean both. A type and its only constructor may share a name (`type Box = | Box (inner: Nat)`): written as a type, `Box` is the type, and the constructor in a value is `Box.Box`.

## A project

The example project in [examples/project/](examples/project/) is a small shop: it reads orders and prints a bill. Its `stitchwort.yaml` is one line:

<!-- snippet: project/stitchwort.yaml -->
```yaml
sources: [src]
```

`sources` lists the folders to read; every `.sw` file under them belongs to the project. An empty file means `sources: [src]`.

The namespace `Shop` is spread over two files. The first declares the model:

<!-- snippet: project/src/Shop/Shop.sw -->
```stitchwort
-- The shop's model: products, prices and orders.
namespace Shop
import Std (List, Map, Nat, Text)

type Product = { name: Text, pence: Nat }

type Order = { product: Text, quantity: Nat }

def catalogue: Map Text Product := Map.fromList [
  ("tea", { name = "tea", pence = 250 }),
  ("milk", { name = "milk", pence = 90 }),
  ("biscuits", { name = "biscuits", pence = 120 })
]

-- The price of an order, or `None` for a product the shop doesn't sell.
def Order.price (order: Order): Option Nat :=
  catalogue.get order.product |> .map (product => product.pence * order.quantity)

-- Orders of the same product, added up, in the product's name order.
def combine (orders: List Order): Map Text Nat :=
  orders.foldLeft Map.empty (totals order => totals.insertWith order.product order.quantity (a b => a + b))
```

The second adds a function to read an order from a line of text. It sees `Order` without an import, because it is in the same namespace, but it has its own imports:

<!-- snippet: project/src/Shop/Parse.sw -->
```stitchwort
-- Reading orders: a second file of the namespace `Shop`. It sees `Order`
-- without an import, but has its own imports.
namespace Shop
import Std (Fail, List, Text)
import Std.Fail (fail, need)

-- "tea 3" is three teas.
def Order.read (line: Text): {Fail} Order := match line.words with
  | [product, quantity] => { product, quantity = need quantity.toNat "expected a quantity, got '${quantity}'" }
  | _ => fail "expected a product and a quantity, got '${line}'"
```

The program is a namespace of its own, `Shop.Report`. A dotted namespace doesn't see its parent's names: it imports what it uses.

<!-- snippet: project/src/Shop/Report.sw -->
```stitchwort
-- The program: read orders, one per line, and print a bill.
namespace Shop.Report
import Shop (Order, combine)
import Std (Fail, IO, List, Map)

def main(): {IO, Fail} () :=
  let orders := IO.readAllLines().map Order.read
  let totals := combine orders
  totals.toList.map printTotal
  IO.print "Total: ${bill orders} pence"

def printTotal (item: (Text, Nat)): {IO} () :=
  let (product, quantity) := item
  IO.print "${quantity} x ${product}"

def bill (orders: List Order): Nat := orders.filterMap .price |> .sum
```

<!-- output: run --project project Shop.Report.main < project/orders.txt -->
```text
4 x biscuits
2 x milk
4 x tea
Total: 1660 pence
```

The tests are in `Shop.Tests`, so running the program never checks them, and `stitchwort test` runs them:

<!-- snippet: project/src/Shop/Tests/Tests.sw -->
```stitchwort
-- The shop's tests, in a namespace of their own so that running the program
-- doesn't check them.
namespace Shop.Tests
import Shop (..)
import Shop.Report (bill)
import Std (Fail, Map)

def read (line: Text): Result Order Text := Fail.toResult (() => Order.read line)

test "reads an order" := read "tea 3" == Ok { product = "tea", quantity = 3 }
test "refuses a bad quantity" := read "tea lots" == Err "expected a quantity, got 'lots'"
test "prices an order" := ({ product = "milk", quantity = 2 }: Order).price == Some 180
test "an unknown product has no price" := ({ product = "cake", quantity = 1 }: Order).price == None
test "combines orders" :=
  (combine [{ product = "tea", quantity = 1 }, { product = "tea", quantity = 2 }]).get "tea" == Some 3
test "bills only what it sells" := bill [{ product = "tea", quantity = 2 }, { product = "cake", quantity = 9 }] == 500
```

<!-- output: test --project project -->
```text
Shop.Tests
  ✓ reads an order                   ran
  ✓ refuses a bad quantity           ran
  ✓ prices an order                  ran
  ✓ an unknown product has no price  ran
  ✓ combines orders                  ran
  ✓ bills only what it sells         ran
6 test(s): 6 passed, 0 failed (0 from the cache)
```

The rules, in brief (the full set is in [projects.md](../projects.md)):

- Every file starts with `namespace N`; only comments may come before it.
- All files of a namespace see each other's declarations, in any order. Imports are per file.
- A namespace uses another by importing from it or writing a full name. Namespaces can't depend on each other in a cycle; definitions within one namespace can.
- A type may have the name of its namespace: with `type Shop` in `Shop`, `import Shop.Schema (…)` still finds the namespace `Shop.Schema`. Only if the type holds something called `Schema` itself (`def Shop.Schema.current` beside the type) does the import mean that.
- `Std`, the library's namespaces (`List`, `Text`, …) and `Main` are reserved as namespace names.
- There is no `private`: anything can be named from anywhere. What a type can hide is its representation, by being `abstract` (below).
- A namespace may add functions to another namespace's type: in `Shop.Tests`, `def Order.isLarge (order: Order): Bool := order.quantity > 10` is `Shop.Tests.Order.isLarge`. `order.isLarge` and `Order.isLarge order` find it in `Shop.Tests` and in files that import it, with `import Shop.Tests (..)` or by name, `import Shop.Tests (Order.isLarge)`, and nowhere else. The library's types can't be added to.
- Files and folders mean nothing to the compiler. The convention, followed by `aoc/`, is a folder per namespace: `Aoc.Year2025.Day01` in `src/Aoc/Year2025/Day01/`, with `Aoc.Year2025.Day01.Tests` and `Aoc.Year2025.Day01.Proofs` in subfolders.

## Abstract types

A library type often has a representation its callers shouldn't depend on: a tally kept as two counts today might be kept as a list of votes tomorrow. `abstract type` hides it. Inside the type's **home**, the namespace that declares it (and the namespaces beneath it), it is an ordinary type. Everywhere else it is used only through the functions and lemmas the home declares:

<!-- snippet: ../../../examples/projects/accept/abstract-type/src/counts.sw@Tally,Tally.empty,Tally.vote,Tally.yeses,Tally.yesesVote -->
```stitchwort
abstract type Tally = { yes: Nat, no: Nat }

def Tally.empty: Tally := { yes = 0, no = 0 }

def Tally.vote (tally: Tally) (choice: Bool): Tally :=
  if choice then { tally | yes = tally.yes + 1 } else { tally | no = tally.no + 1 }

def Tally.yeses (tally: Tally): Nat := tally.yes

theorem Tally.yesesVote ∀ (tally: Tally) (choice: Bool):
    (tally.vote choice).yeses = if choice then tally.yeses + 1 else tally.yeses :=
  cases choice
```

Outside `Counts`, building a `Tally` from its fields, reading or updating `yes`, or taking a tally apart with a pattern is an error, and the message lists what to use instead:

<!-- output: check --project ../../../examples/projects/reject/abstract-type-field -->
```text
[E-ABSTRACT] Error: `Tally` is abstract: its field `yes` can't be read outside `Counts`
   ╭─[ abstract-type-field/src/voting.sw:6:40 ]
   │
 6 │ def yesOf (tally: Tally): Nat := tally.yes
   │                                        ─┬─
   │                                         ╰─── reads `Tally`'s representation
   │
   │ Note 1: outside `Counts`, a `Tally` is made, read and changed with its functions: `Tally.empty`, `Tally.vote`, `Tally.yeses`
   │
   │ Note 2: if none of them does what you need, a function is missing from `Tally`'s library: add it in `Counts`, stated with `Tally`'s functions only
───╯
1 error: in `Voting.yesOf`
```

The home's functions are sealed outside it as well: they compute on values, not on variables. `byComputing` still proves a fact about a value with no variables in it, such as `(count [True, False, True]).yeses = 2`, but a proof about a variable `tally` can't unfold `Tally.vote`: it uses the home's lemmas, such as `Tally.yesesVote`, and a missing lemma is added in the home. So the home can change the representation, keeping its lemmas true, without breaking any proof outside it. An abstract type gets no derived `==`, `show` or ordering either: the home declares the instances it wants, written with its functions. `==` and the ordering are a line each, from a key that tells the values apart and the proof that it does (for a `new` type, its `value` and the generated `ext`):

<!-- snippet: ../../../examples/accept/deceq-by-key.sw@Voter,Voter.instDecEq,Voter.instOrd -->
```stitchwort
abstract type Voter = new Nat

instance Voter.instDecEq: DecEq Voter := DecEq.byKey (.value) Voter.ext

instance Voter.instOrd: Ord Voter := Ord.byKey (.value) Voter.ext
```

The home may declare ordinary types and abilities too, which are as public as anywhere; only the functions it writes about them are sealed with the rest. The details are in [syntax.md](../syntax.md#abstract-types).

### A type that is never shown

A password, a token or a signing key should not turn up in a log line because the record holding it was printed. Declared with `new`, a wrapper still gives its contents away: `key.value` reads them anywhere, and it prints as what it wraps. Declared `abstract type … = new Text`, it gives nothing away that its home does not choose to: nothing outside reads `.value`, and since an abstract type gets no derived `==`, `show` or ordering, it prints only as its home says.

<!-- snippet: secret.sw#api-key -->
```stitchwort
--| A customer's API key. It prints as `<api key>`, has no
--| `==`, and outside `Keys` only `ApiKey.reveal` reads it.
abstract type ApiKey = new Text

def ApiKey.of (text: Text): ApiKey := ApiKey text

def ApiKey.reveal (key: ApiKey): Text := key.value

instance ApiKey.instShow: Show ApiKey := Show.fromText (_ => "<api key>")
```

Outside `Keys`, `key.value` is `E-ABSTRACT`, as `tally.yes` was above, and `key == other` is `E-INSTANCE-NONE`: there is no `==` to compare keys with. A record holding an `ApiKey` prints the key as `<api key>`, and has no derived `==` of its own.

The standard library has this type ready for the commonest case: `Secret` (`import Std (Secret)`) prints as `***`, has no `==`, no ordering and no JSON form, and is read in one way, `secret.reveal`, so searching a program for `reveal` finds every place a secret leaves its wrapper. `Secret.of text` makes one, and `Secret.fromEnv "NAME"` reads an environment variable straight into one, so its value is never plain text in the program.

<!-- snippet: secret.sw#secret -->
```stitchwort
type Settings = { port: Nat, signingKey: Secret, partner: ApiKey }

def Settings.read (): {Env} Option Settings :=
  (Secret.fromEnv "SIGNING_KEY").map (signingKey => { port = 8080, signingKey, partner = ApiKey.of "pk_live_7f3a9" })

test "printed settings show neither" :=
  Env.fixed [("SIGNING_KEY", "hunter2")] (() => "${Settings.read ()}")
    == "Some { port = 8080, signingKey = ***, partner = <api key> }"

test "the one way to read each" :=
  Env.fixed [("SIGNING_KEY", "hunter2")] (() => (Settings.read ()).map .signingKey.reveal) == Some "hunter2"
```

A `Secret` is a habit the compiler helps with, not a vault. Text that `reveal` gave is ordinary text again; a password typed as `Text` is not a secret, and nothing notices; and `secret.reveal == offered` stops at the first character that differs, so its timing says how much of a guess was right. Compare two secrets with `secret.same (Secret.of offered)` instead: it gives the same answer, and its time depends on the lengths only, as far as the library under it manages. Std keeps to the same rule for what it prints itself: a printed request or response shows `***` for the value of `authorization`, `proxy-authorization`, `cookie` and `set-cookie`.

## The standard library

The library's source comes with the compiler: `stitchwort std-source List/Toolkit.sw` prints a file; in the editor, go to definition opens it. To find out what a function does without reading its file, `stitchwort doc List.filterMap` prints its header, the comment above it, the tests and theorems named after it as examples, and the theorems about it; `stitchwort doc List` lists what a namespace declares, with a line on each (`--theorems 0` skips the check, for an instant answer). A few conventions run through it:

- The main argument comes first, then the other arguments, then any function arguments: `List.map xs f`, `Text.split line ','`, `Map.get map key`, `xs.foldLeft 0 (sum n => sum + n)`. Dot notation and pipes put the value there (`xs.map f`, `xs |> .map f`), and a function ending in a lambda suits a lambda that spans lines. A function with two arguments of the same type is named so that the dot reads as a sentence: `t.startsWith p`, `a.sub b`, `xs.append ys`.
- Functions are total. Where an answer may not exist, the result is an `Option` (`List.maximum`, `Text.toNat`, `Map.get`), or the function takes a default (`getOrElse`, `List.headOr`).
- Most functions come with theorems about them, named after what they say (`List.lengthMap`, `Nat.addComm`), for use in proofs.

### Lists

<!-- snippet: library.sw#lists -->
```stitchwort
def scores: List Nat := [7, 3, 9, 3, 5]

test "map and filter" := (scores.filter (n => n > 4)).map (n => n * 10) == [70, 90, 50]
test "folds" := scores.foldLeft 0 (sum n => sum + n) == scores.sum
test "searching" := scores.find (n => n > 7) == Some 9 ∧ scores.findIndex (n => n == 9) == Some 2
test "exactly one" := scores.filter (n => n > 8) |> .only == Some 9 ∧ scores.only == None
test "sorting and dedup" := scores.sort.dedupAdjacent == [3, 5, 7, 9]
test "slicing" := scores.take 2 == [7, 3] ∧ scores.drop 3 == [3, 5] ∧ scores.slice 1 3 == [3, 9]
test "zipping" := List.zipWith [1, 2, 3] [4, 5, 6] (a b => a * b) == [4, 10, 18]
test "ranges" := 0 ..< 4 == [0, 1, 2, 3] ∧ 2 ..= 5 == [2, 3, 4, 5]
test "with an index" := ["a", "b"].withIndex == [(0, "a"), (1, "b")]
test "every order" := [1, 2, 3].permutations.length == 6 ∧ [1, 2].permutations == [[1, 2], [2, 1]]
test "maximum of an empty list" := ([]: List Nat).maximum == None
```

`xs.slice from until` is the elements from index `from` up to, not including, `until`, as `Text.slice` is for texts. A list has no `.tail`: the list without its first item is `xs.drop 1`, which is `[]` for an empty list. Others worth knowing: `count`, `all`, `any`, `flatMap`, `concatMap`, `scanLeft` (the running results, start first, as a `NonEmptyList`: `.tail` leaves the start out, `.last` is the final result), `partition`, `span`, `takeWhile`, `dropWhile`, `chunksOf`, `windows` (sliding windows), `transpose`, `permutations` (every order of the list: `[1, 2, 3].permutations` has all 6, `n!` for `n` elements, proved by `lengthPermutations` and `memPermutations`), `reverse`, `sortOn`, `sortBy`, `sortDescending` and `sortOnDescending` (biggest first, ties keeping their order), `maxBy`, `minBy` (which take the first on a tie; `maxAllBy` and `minAllBy` give every tied element, and `maxUniqueBy` and `minUniqueBy` give the one winner, or `None` when two tie), `occurrences`, `getOr`, `replicate`, `maximumOf` and `minimumOf` (the largest and smallest value of a function over the list; a `NonEmptyList` also has `minMaxOf`, both in one pass), `findMap` (the first `Some` a function gives) and `somes` (the values inside the `Some`s). `Option.flatten` joins two layers of `Option`, and `f.uncurry` turns a function of two arguments into one of a pair (`pairs.sumBy distanceTo.uncurry`). `map`'s function may also perform abilities ([chapter 8](08-abilities.md)). `xs.only` is `Some x` when the list is exactly `[x]` and `None` for any other length, so a search that must find one thing reads `candidates |> .only |> .orFail "no single candidate"` (`NonEmptyList.only` is the same).

### Ranges

`a ..< b` is the numbers from `a` up to, not including, `b`, and `a ..= b` is the numbers from `a` through `b`. Both are written with spaces. A range is an ordinary list of `Nat`s (the call `List.range a b`), so everything above works on it, and an end below the start gives `[]`.

<!-- snippet: library.sw#ranges -->
```stitchwort
def squares (n: Nat): List Nat := 0 ..< n |> .map (i => i * i)

test "up to, not including" := 0 ..< 3 == [0, 1, 2]
test "through" := 1 ..= 3 == [1, 2, 3]
test "nothing when the end is below the start" := 5 ..< 2 == []
test "mapping over a range" := squares 4 == [0, 1, 4, 9]
test "range membership" := 3 in 0 ..< 5 ∧ 5 !in 0 ..< 5
test "in a spread" := [0, ..2 ..< 5, 9] == [0, 2, 3, 4, 9]
test "each number of a range" := Each.collect (() => each (1 ..= 3) * 10) == [10, 20, 30]

theorem inRange ∀ (x n: Nat) (h: x < n): x ∈ 0 ..< n := arithmetic

theorem upTo ∀ (x n: Nat) (h: x ∈ 0 ..< n): x < n := arithmetic

theorem pastEnd ∀ (x n: Nat) (h: x ∉ 0 ..< n): n ≤ x := arithmetic
```

`0 ..< n` is the usual way to count `n` things from zero, and `1 ..= n` the way to say "1 to n". The end can be any expression (`0 ..< xs.length`), but a range binds more loosely than `++` and `+`, and more tightly than `==`, `in` and `|>`: `x in 0 ..< n` is `x in (0 ..< n)`, and `0 ..< n |> .map f` is `(0 ..< n) |> .map f`. A method on a range needs brackets, `(0 ..< n).length`, since a dot binds tighter; the pipe reads better. In a spread a range needs no brackets, `[0, ..2 ..< 5, 9]`.

In a proof, `arithmetic`, `auto` and `byFacts` read `x ∈ a ..< b` (and `..=`) as the two bounds `a ≤ x` and `x < b`, and prove such a membership from them, as the first two theorems above do. They also read `x ∉ a ..< b`, as one of the two failing, and see through a name for a range, `def minutes: List Nat := 0 ..< 1440`. For a value chosen by an `if`, `auto` takes each branch in turn, so an `[auto h: n ∈ 0 ..< 100]` is found for `if b then 5 else 80`; in a proof you write, `cases then arithmetic` does that. A membership in a list written out, `x ∈ [1, 2, 3]`, they read as one case per element. `List.memRange` says the same as a lemma, `x ∈ a ..< b ↔ a ≤ x < b`, and `List.lengthRange` gives the length. As a `Bool`, `x in a ..< b` is two comparisons, however long the range (`List.inRange`; `List.inRangeIff` and `List.containsRange` tie it to the membership and to `contains`). A range is never written in brackets: `[0 ..< n]` is a list holding one list, which is almost never meant, so it gets the warning `W-RANGE-IN-BRACKETS` (write `[(0 ..< n)]` if the nesting is). `[2..n]`, as in Haskell, is a syntax error that says to write `2 ..= n` for a range or `[2, ..n]` for a spread.

There is no syntax for a step. `List.stepRange from until step` gives the numbers `from`, `from + step`, … below `until`, built directly (the cost is the count, not a filter over the whole range), and `xs.everyNth step (from := r)` keeps every `step`-th element of a list from index `r`, as Python's `xs[r::step]` does; `text.everyNth` does the same for characters. A step that doesn't divide the gap stops at the last number below the end, and an offset past the end gives `[]`. A step of 0 gives just the first number or element, so `List.memStepRange`, `x ∈ List.stepRange a b p ↔ a ≤ x < b ∧ (x - a) % p = 0`, holds for every step. `List.lengthStepRange` gives the length, `List.everyNthIndex` reads an element of `everyNth` as an element of the list (index `r + i * p`), and `List.everyNthRange` says `(a ..< b).everyNth p` is `List.stepRange a b p`.

<!-- snippet: library.sw#stepped-ranges -->
```stitchwort
test "numbers a step apart" := List.stepRange 1 10 3 == [1, 4, 7]
test "every third element from index 1" := [0, 1, 2, 3, 4, 5, 6].everyNth 3 (from := 1) == [1, 4]
test "every other letter" := "abcdefg".everyNth 2 == "aceg"

theorem steppedMembership ∀ (x: Nat) (h: x ∈ List.stepRange 1 10 3): (x - 1) % 3 = 0 :=
  (List.memStepRange x 1 10 3).forward h |>.right
```

On `Int` ends, `a ..< b` and `a ..= b` are lists of `Int`s (`Int.range a b`), chosen by the ends' type, with the same reading in proofs, the same two-comparison test, and the facts `Int.memRange` and `Int.lengthRange`. Both ends are then `Int`s: a `Nat` end is a type mismatch, turned into an `Int` with `.toInt`. A range of numerals alone takes its type from what's expected: with `x: Int`, `x in 0 ..< 3` and `x ∈ 0 ..< 3` are `Int` ranges, as is `0 ..< 3` where a `List Int` is expected, and otherwise it is a `Nat` range. Other types (`Char`, `Text`) don't have ranges yet.

<!-- snippet: library.sw#int-ranges -->
```stitchwort
def columns (left right: Int): List Int := left ..= right

test "an Int range" := columns (-2) 1 == [-2, -1, 0, 1]
test "empty past the end" := columns 1 (-1) == []

theorem column ∀ (x left right: Int) (h: x ∈ left ..= right): left ≤ x := arithmetic

def isDigit (x: Int): Bool := x in 0 ..< 10

test "numerals take Int from x" := isDigit 7 && !isDigit (-1)

theorem digit ∀ (x: Int) (h: x ∈ 0 ..< 10): x < 10 := arithmetic
```

### Option and Result

<!-- snippet: library.sw#option -->
```stitchwort
def lookupAge (name: Text): Option Nat := if name == "Ada" then Some 36 else None

test "map" := (lookupAge "Ada").map (age => age + 1) == Some 37
test "getOrElse" := (lookupAge "Bob").getOrElse 0 == 0
test "flatMap" := (lookupAge "Ada").flatMap (age => if age > 18 then Some "adult" else None) == Some "adult"
test "filterMap" := ["1", "x", "3"].filterMap Text.toNat == [1, 3]
```

<!-- snippet: library.sw#result -->
```stitchwort
def parseAge (text: Text): Result Nat Text := match text.toNat with
  | Some age => Ok age
  | None => Err "not a number: '${text}'"

test "ok" := parseAge "36" == Ok 36
test "err" := parseAge "old" == Err "not a number: 'old'"
test "map over Ok" := (parseAge "36").map (age => age * 2) == Ok 72
test "traverse stops at the first Err" := Result.traverse ["1", "x", "y"] parseAge == Err "not a number: 'x'"
```

### Either

Some values are one of two kinds, and neither kind is a failure: a word is a number or it isn't, a line is an instruction or a comment, and a test splits a list into what it keeps and what it drops. `Either a b` says exactly that: the value is `Left` of an `a` or `Right` of a `b`. `Result a e` has the same shape, but its names promise more: `Ok` and `Err` say success and failure. Use `Result` when one side is an error, and `Either` when both sides are ordinary values.

`Either` is not in the prelude, so a file writes `import Std (Either)`. The two sides are equal: neither one is the "right" one to have.

<!-- snippet: library.sw#either -->
```stitchwort
def wordOrNumber (word: Text): Either Nat Text := match word.toNat with
  | Some n => Left n
  | None => Right word

test "one of two kinds" := wordOrNumber "7" == Left 7 ∧ wordOrNumber "go" == Right "go"
test "partitionMap sorts both ways in one pass" :=
  ["1", "go", "20", "5"].partitionMap wordOrNumber == MkPair [1, 20, 5] ["go"]
test "a function for each side" :=
  (wordOrNumber "7").map (n => n + 1) (word => word.length) == Left 8
    ∧ (wordOrNumber "go").map (n => n + 1) (word => word.length) == Right 2
test "toResult, when one side is an error" := (wordOrNumber "go").toResult == Err "go"
```

`partitionMap` applies its function to every element and puts the `Left`s and the `Right`s in two lists, each in order, in one pass. It is `filterMap .left` and `filterMap .right` in one pass, as `List.partitionMapFilters` states; `List.partition` is the same when the test is a `Bool`.

`Either` has the helpers the other types have too: `elim` takes a function for each side and gives one result, `map` takes one for each side, `mapLeft` and `mapRight` change one side and keep the other, `swap` turns `Left` into `Right` and back, `isLeft` and `isRight` are the predicates, `left` and `right` give an `Option` of one side's value, and `leftOr` and `rightOr` give that value or a fallback. `toResult` and `Result.toEither` convert between the two, keeping the type parameters in place: a `Left` becomes an `Ok`, and a `Right` an `Err`.

A file that declares its own `Left` or `Right` keeps them: a constructor's short name belongs to the file, as [chapter 3](03-data.md#two-types-with-one-constructor-name) explains. Such a file writes `Either.Left` and `Either.Right` for this type's, as `examples/accept/either-own-constructors.sw` does:

<!-- snippet: ../../../examples/accept/either-own-constructors.sw@Turn,split -->
```stitchwort
type Turn = | Left (distance: Nat) | Right (distance: Nat)

def split (turns: List Turn): Pair (List Nat) (List Nat) :=
  turns.partitionMap (match
    | Left d => Either.Left d
    | Right d => Either.Right d)
```

### Text

`Text` functions count Unicode characters, not bytes or UTF-16 units:

<!-- snippet: library.sw#text -->
```stitchwort
test "split and join" := ("a,b,c".split ',').join '-' == "a-b-c"
test "words and lines" := "two  words".words == ["two", "words"] ∧ "a\nb\n".lines == ["a", "b"]
test "numbers" := "42".toNat == Some 42 ∧ "-7".toInt == Some (-7)
test "toNat does not trim" := " 42 ".toNat == None ∧ " 42 ".trim.toNat == Some 42
test "trim and slices" := "  tea ".trim == "tea" ∧ "teapot".take 3 == "tea"
test "prefixes" := "L68".stripPrefix "L" == Some "68"
test "replace, reverse and filter" :=
  "a-b-c".replace "-" "+" == "a+b+c" ∧ "abc".reverse == "cba" ∧ "a1b2".filter .isAsciiDigit == "12"
test "length counts characters" := "héllo".length == 5
test "by position" := "teapot".get 3 == Some 'p' ∧ "teapot".slice 3 6 == "pot" ∧ "teapot".getOr 9 '.' == '.'
test "concat" := Text.concat ["tea", "", "pot"] == "teapot"
```

When a program runs, reading a text by position is cheap: `get`, `getOr`, `slice`, `take`, `drop`, `uncons` and `length` each take one step whatever the text's length, and a slice shares the text's characters rather than copying them. So a lexer can walk a source with `source.get pos` and cut each token out with `source.slice start pos`. Building a text piece by piece with `++` copies what came before each time; collect the pieces and join them once with `Text.concat` (or `joinWith`).

`join` puts a character between the texts, and `joinWith` a text: `Text.join ["a", "b"] ','` and `["a", "b"].joinWith ", "`.

Beside `trim`, a text has `trimStart` and `trimEnd`; `reverse`, `map` and `filter` work on its characters; and `replace text pattern replacement` changes each non-overlapping occurrence of `pattern`, left to right (an empty pattern changes nothing).

Note that `Text.toNat` and `Text.toInt` don't trim spaces, while `Text.toNatOrFail` and `Text.toIntOrFail` do ([chapter 8](08-abilities.md)).

### Map and Set

`Map k v` is a map ordered by its keys, which need an `Ord` instance (every declared type has one). `Set k` is the same without values. Both print, compare and convert to lists in key order, and two maps with the same entries are equal, however they were built. `pairs.toMap` and `xs.toSet` build a map or set from a list, and `sets.unionAll` unions a list of sets:

<!-- snippet: library.sw#map -->
```stitchwort
def wordCounts (words: List Text): Map Text Nat :=
  words.foldLeft Map.empty (counts word => counts.insertWith word 1 (a b => a + b))

test "counts" := (wordCounts ["a", "b", "a"]).get "a" == Some 2
test "missing key" := (wordCounts ["a"]).get "z" == None
test "in key order" := (wordCounts ["b", "a", "b"]).toList == [("a", 1), ("b", 2)]
test "group by" :=
  (["tea", "milk", "pot"].groupBy (word => word.length)).get 3 |> .map (group => group.toList) == Some ["tea", "pot"]
test "from pairs" := [(2, "b"), (1, "a")].toMap == Map.fromList [(1, "a"), (2, "b")]
test "equal however built" := Map.fromList [(1, "a"), (2, "b")] == Map.fromList [(2, "b"), (1, "a")]
test "the most common word" := (wordCounts ["b", "a", "b"]).maxBy (word count => count) == Some ("b", 2)
test "and only its key" := (wordCounts ["b", "a", "b"]).maxKeyBy (word count => count) == Some "b"
test "the first of equals" := (wordCounts ["b", "a"]).maxKeyBy (word count => count) == Some "a"
```

`maxBy` and `minBy` find the entry with the largest or smallest value of a function of the key and the value, and `maxKeyBy` and `minKeyBy` give just its key; an empty map gives `None`, and among equal results the smallest key wins, so the answer doesn't depend on how the map was built. `maxKeysBy` and `minKeysBy` give every key tied for the best, in key order.

<!-- snippet: library.sw#set -->
```stitchwort
def seen: Set Nat := [3, 1, 3, 2].toSet
def sets: List (Set Nat) := [[1, 2].toSet, [2, 3].toSet]

test "duplicates go" := seen.size == 3 ∧ seen.toList == [1, 2, 3]
test "membership" := seen.contains 2 ∧ ¬(seen.contains 5)
test "set algebra" := Set.union seen [9].toSet == [1, 2, 3, 9].toSet
test "union a list of sets" := sets.unionAll == [1, 2, 3].toSet

def firstRepeatFrom (items: List Nat) (set: Set Nat): Option Nat := match items with
  | [] => None
  | [x, ..rest] =>
    match set.insertNew x with
      | None => Some x
      | Some bigger => firstRepeatFrom rest bigger

def firstRepeat (items: List Nat): Option Nat := firstRepeatFrom items Set.empty

test "insertNew: first repeat" := firstRepeat [3, 1, 4, 1, 5] == Some 1 ∧ firstRepeat [3, 1, 4] == None
```

`set.insertNew key` is for a search that remembers where it has been: it is `None` when `key` is already in the set, and otherwise `Some` of the set with `key` added, so one call both asks and records.

### Bag

`Bag k` counts things: a multiset, items with how many of each. `xs.toBag` counts a list, `bag.count x` is how many `x` there are (0 for none), `add`, `addCount` and `take` change one item's count, `size` is the number of items in all, `toList` lists them in order with their repeats, `toSet` gives the distinct items, `entries` lists each distinct item once with its count, in item order (`[3, 1, 3].toBag.entries` is `[(1, 1), (3, 2)]`), and `mostCommon` finds the item with the largest count (the smallest on a tie, `None` for an empty bag), and `mostCommonAll` lists every item tied for the largest count, in item order (`[2, 1, 2, 1, 3].toBag.mostCommonAll` is `[1, 2]`, and `[]` for an empty bag). Reach for `entries` rather than `bag.counts` to walk the counts: the library proves what it lists (`Bag.memEntries`, `Bag.entriesDistinct`, `Bag.sumEntries`), so a proof never needs the map. `bag.toMap` is the `Map` of counts, for code that works on maps (`Map.filter`, `Map.values`), with `Bag.getToMap` to read it in a proof. `Bag` is an abstract type (`docs/syntax.md`, "Abstract types"): outside the library its fields can't be read, and its functions compute on values but not on variables, so a proof about a bag uses these lemmas. `x ∈ bag` is membership, `bag.contains x = True`, as it is on a set or a map, and `Bag.containsReads` reads it as a count of at least 1 (`examples/accept/bag-membership.sw`):

<!-- snippet: library.sw#bag -->
```stitchwort
def votes: Bag Text := ["tea", "coffee", "tea"].toBag

test "how many" := votes.count "tea" == 2 ∧ votes.count "juice" == 0
test "in all" := votes.size == 3 ∧ votes.toList == ["coffee", "tea", "tea"]
test "the most common" := votes.mostCommon == Some "tea"
test "all the most common" := ["tea", "coffee"].toBag.mostCommonAll == ["coffee", "tea"]
test "take one" := (votes.take "tea").count "tea" == 1
test "taken down to nothing" := (["tea"].toBag.take "tea") == Bag.empty
test "the same counts" := votes == ["tea", "tea", "coffee"].toBag
```

A bag never holds a count of 0: taking the last `x` removes it, and taking an `x` the bag doesn't have leaves it as it was. So two bags with the same counts are equal however they were built (`Bag.ext`), and `isEmpty` means there is nothing in it. Each count is backed by a proof that it is at least 1, checked by the compiler and free when the program runs. The library proves what each operation does to the counts (`Bag.countAdd`, `Bag.countTake`, `Bag.countFromList`), that a list's bag holds the list's items (`Bag.toListPerm`), and that taking an item the bag holds makes it smaller (`Bag.sizeTakeLess`, `Bag.sizeTakeMostCommon`), so a loop that takes one item at a time ends by `decreasing bag.size` ([chapter 7](07-recursion.md)). Operations on two bags (`addAll`, `union`, `intersect`, `difference`) are planned.

### BiMap

`BiMap k v` is a one-to-one map: each key has at most one value and each value at most one key, and both lookups are fast. `bimap.get key` is the value of a key and `bimap.keyOf value` the key of a value (each `Option`), `contains` and `containsValue` ask whether one is bound, `size`, `isEmpty`, `toList` (the pairs in key order) and `toMap` (the forward `Map`) read it, and `inverse` turns the pairs round, so what works on keys works on values: removing by value is `bimap.inverse.remove value |> .inverse`. Adding is checked: `bimap.insertNew key value` is `None` when the key or the value is already bound (even to each other), as `set.insertNew` is for a set, and `BiMap.fromList pairs` (or `pairs.toBiMap`) is `None` when any key or value repeats. A program that knows a pair is fresh writes `.orFail "…"` on the result, which is then also the check that nothing is placed twice. `bimap.remove key` takes a pair out (the same bimap if the key isn't there), and `==` and `${…}` go by the pairs. `key ∈ bimap` is membership of its keys, `bimap.contains key = True`, as on a set or a map, so `value ∈ bimap.inverse` is `bimap.containsValue value`. `BiMap` is an abstract type (`docs/syntax.md`, "Abstract types"), a forward `Map`, a backward `Map` and a proof, erased when the program runs, that they agree, so a proof about one uses the library's lemmas (`BiMap.getKeyOf`, `BiMap.getInjective`, `BiMap.insertNewNone`, `BiMap.getFromList`):

<!-- snippet: library.sw#bimap -->
```stitchwort
def seats: BiMap Text Nat := (BiMap.fromList [("ada", 1), ("grace", 2)]).getOrElse BiMap.empty

test "both ways" := seats.get "ada" == Some 1 ∧ seats.keyOf 2 == Some "grace"
test "turned round" := seats.inverse.get 2 == Some "grace"
test "a taken seat" := !(seats.insertNew "alan" 1).isSome
test "a free seat" := (seats.insertNew "alan" 3).map (m => m.size) == Some 3
test "a repeated seat" := !(BiMap.fromList [("ada", 1), ("grace", 1)]).isSome
test "removed" := (seats.remove "ada").get "ada" == None ∧ (seats.remove "ada").keyOf 1 == None
```

A replacing `insert`, which drops the old pair of the key and of the value, is planned.

### Rat

`Rat` is exact fractions, for arithmetic that must not round, such as solving equations by elimination. `Rat.fraction n d` is `n / d` for an `Int` `n` and a positive `Nat` `d` (the compiler checks `d` isn't 0 when it's a number), and `Rat.ofInt`, `Rat.ofNat` and `n.toRat` make whole numbers. A `Rat` is always in lowest terms with the sign on top, so `Rat.fraction 2 4` is `1/2`, `x.num` and `x.den` read the parts, and `==`, `<`, sets and maps go by value. `+`, `-`, `*` and prefix `-` work as on `Int`. Dividing is `x.div y` and the reciprocal `x.inv`; dividing by 0 gives 0, as for `Nat` and `Int` (`x.div Rat.zero = Rat.zero`), and `x.divChecked y` is `None` for a zero divisor instead. `${x}` shows a `Rat` exactly: as a decimal where its decimal form ends (`0.75`, `-0.5`, `0.125`, in full), as `1/3` where it doesn't, and as `5` for a whole number; the decimal reads back as the same `Rat`. `x.isInteger` asks whether it is one and `x.toIntChecked` gives it as `Some n`. `x.floor`, `x.ceil`, `x.trunc` and `x.round` give an `Int` (a tie in `round` goes up, as in `Float.round`: `(2.5).round` is `3`), `x.abs` a `Rat`, and `x.sign` is `-1`, `0` or `1`. `Rat.ofText "0.75"` reads a `Rat` back (`3/4`, `-2` and `-0.75` too, as an `Option`), `x.toDecimalText 4` writes one rounded to 4 places, `x.toFloat` is the nearest `Float`, and `Float.toRat y` gives a `Float`'s exact value (`None` for the NaN and the infinities), which is not what its decimal says: `Float.toRat 0.1` is `3602879701896397/36028797018963968`. `Rat` is a commutative ring, so `algebra` proves its equations ([chapter 10](10-proofs.md)), and the library proves the field laws: `x * x.inv = Rat.one` (`Rat.mulInv`) and `a.div p * p = a` (`Rat.divMulCancel`) for nonzero `x` and `p`. Numerals, decimals and `/` make `Rat`s too, exactly, wherever a `Rat` is expected, and a decimal with nothing saying its type is one ([chapter 2](02-values-and-definitions.md)); `Rat.fraction` builds one from its parts:

<!-- snippet: library.sw#rat -->
```stitchwort
def half: Rat := Rat.fraction 1 2
def third: Rat := Rat.fraction 1 3

test "exact sums" := half + third == Rat.fraction 5 6
test "lowest terms" := Rat.fraction 2 4 == half ∧ (Rat.fraction (-4) 6).num == -2
test "shown" := "${half - Rat.one}" == "-0.5" ∧ "${third}" == "1/3" ∧ "${Rat.fraction 10 2}" == "5"
test "divided" := half.div third == Rat.fraction 3 2
test "whole numbers" := (Rat.fraction 10 2).toIntChecked == Some 5 ∧ half.toIntChecked == None
test "in order" := third < half ∧ [half, third, half].toSet.size == 2
test "whole parts" := (2.5).floor == 2 ∧ (2.5).round == 3 ∧ (-2.5).abs == 2.5 ∧ (-2.5).sign == -1
test "text" := Rat.ofText "0.75" == Some 0.75 ∧ third.toDecimalText 4 == "0.3333"
test "doubles" := Float.toRat (0.1: Float) == Some (Rat.fraction 3602879701896397 36028797018963968)
```

### Array

Reach for an `Array a` when a program keeps **indexed state and updates it in a loop**: a table of counters, a board of cells, the numbers a game has said so far. A list reads and changes position `i` in `i` steps, so a loop over a million positions is quadratic; an array does either in one step. When you only walk a collection from one end to the other, or build it once and read it, a `List` is simpler and as fast.

An array is not in the prelude: write `import Std (Array)`. Building one from a list with `.toArray` (a dot call, as ever) needs no import.

<!-- snippet: library.sw#array -->
```stitchwort
def tally (digits: List Nat): Array Nat :=
  digits.foldLeft (Array.replicate (count := 10) 0) (counts digit => counts.modify digit (n => n + 1))

test "an array of counts" := (tally [3, 1, 3, 3]).toList == [0, 1, 0, 3, 0, 0, 0, 0, 0, 0]
test "get gives an Option" := (tally [3]).get 3 == Some 1 ∧ (tally [3]).get 10 == None
test "getOr gives a fallback" := (tally [3]).getOr 12 0 == 0
test "set out of range changes nothing" := ([5, 6].toArray).set 2 9 == [5, 6].toArray

test "getLt needs no Option when the index is in range" := ([7, 8, 9].toArray).getLt 1 == 8
test "filter, take and append" :=
  ([1, 2, 3, 4].toArray).filter (n => n > 2) == [3, 4].toArray
    ∧ ([1, 2, 3].toArray).take 2 == [1, 2].toArray
    ∧ ([1].toArray).append [2].toArray == [1, 2].toArray
```

Nothing panics. `get array i` is an `Option`, `None` past the end; `getOr array i fallback` takes the answer for that case; and `getLt array i` takes a proof that `i < array.size`, found by `auto` where the compiler can see it (as for a literal array above, or after a check such as `if i < array.size`), so the result needs no `Option` at all. `set array i x` past the end leaves the array unchanged, as `List.set` does, and so do `modify` and `swap`. The rest: `size`, `push`, `pop`, `copy`, `replicate`, `tabulate`, `map`, `filter`, `find`, `foldLeft`, `foldRight`, `any`, `all`, `count`, `contains`, `reverse`, `take`, `drop`, `append`, `withIndex`, `toList` and `toVec`. Two arrays are equal when their lists are, and `toList` is what a proof sees: an array *is* its list, so every list lemma applies, and the proofs about a program that uses arrays are the proofs about the lists it would have used.

**In place.** `set`, `push`, `pop` and `modify` take the array and give back a new one, but when nothing else holds the old one, `stitchwort run` (native code or `--machine`, and the playground) changes the same buffer instead of copying it. That is what makes the loop above linear. It only works while you pass the new array on and don't use the old one again. If you do (the old array is kept in a variable you read later, a `Map`, a closure), the first change must copy it first: the answer is still right, but that step takes time in proportion to the array's size, which brings back the cost you used an array to avoid. Under `--js` (and in exported JavaScript) an array is a *version array*: the newest version holds the buffer and an older one a record of the changes since, so changing the newest is one step too and nothing is copied; reading or changing an old version rebuilds it first, which takes time in proportion to the changes made after it. So the advice is the same everywhere: pass the new array on.

`check` tells you where this happens, before anything runs: a change that will copy its array gets a warning, `W-ARRAY-COPY`, which points at the change and at what still holds the array (a later use, a lambda that captured it, the record it came from, a top-level constant):

```
[W-ARRAY-COPY] Warning: this `set` copies its array: it is used again afterwards
```

Reorder the code so that the change is the array's last use, or, where you mean to keep both versions, say so with `array.copy`: it makes a new array with the same elements (to a proof, `array.copy = array`), which the change then takes over with no warning. Uses of the old array inside a proof don't count: a proof never runs.

<!-- snippet: library.sw#array-copy -->
```stitchwort
-- The board before a move and after it, side by side: the copy is meant.
def withMove (board: Array Nat) (i: Nat): (Array Nat, Array Nat) := (board, board.copy.set i 1)

test "a copy leaves the original as it was" := withMove [0, 0].toArray 1 == ([0, 0].toArray, [0, 1].toArray)
```

**The rule in short.** A change is in place when it holds the only reference to the array. These keep another one: using the same variable again after the change; using the record the array came from again (reading `game.turn` after `game.seen.set …` copies; read what you need first, then change); a closure that captured the array and is still around; a `Map`, tuple or record that holds it. These don't: the array's last use, a number read from it (`array.getOr i 0` holds nothing of it), a parameter or closure capture nothing reads, an array matched out of a parameter that nothing uses again (`match state with | Some a => a.push i`: the caller that keeps its `state` pays the copy at the call, and `check` warns there). `check`'s warning is the prediction; `stitchwort run --machine --profile` ends with `array copies: none`, or the count, which is what actually happened (details: docs/proposals/arrays.md §6.6).

A run that makes many large copies says so when it ends:

```
note: an array was copied 4000 times (20000000 elements in all, the largest 5000) because something else still held it; copied in `Day.step` (4000 copies, 20000000 elements). `set`, `push` and `pop` change an array in place only when nothing else holds it, so keep one version in use and pass it on (docs/proposals/arrays.md §6.1)
```

It appears after ten copies that add up to ten thousand elements or more, from `stitchwort run` and, once per test that makes them, from `stitchwort test` (a test whose result is cached doesn't run, so says nothing). It names the (up to three) definitions whose `set`, `push` or `pop` copied the most elements; native code and the machine name them, `--js` has no note. It means some loop is holding on to an old version of the array: look for a place that uses the array both before and after a `set`, such as comparing the new array with the old one, or a step that returns a pair containing both. The note never appears for an array that is changed in place, and a few small copies never trigger it.

A common case is a loop whose state is a pair, an array and a total. A step that reads the array from the pair, `state.fst.pop`, and in some branch returns `state` unchanged, keeps the whole pair, array included, alive across the change, so `pop` copies on every turn. Take the pair apart first, use only its parts, and rebuild the pair from them:

```
match state with
  | (array, total) => match array.pop with
    | Some (rest, x) => (rest, total + x)
    | None => (Array.empty, total)
```

Here the pair is gone once it is matched, so `pop` holds the only reference. (Returning `(array, total)` in the `None` arm would use `array` again after `pop` and copy, which is why that arm starts afresh.) `stitchwort run --machine --profile` says `array copies: none` for this form, where the `state.fst.pop` form copies every turn. `check` may still warn here, since the step is a callback and the function calling it could keep what it passes; the run is the measure.

### Bytes

A `Bytes` is a run of bytes: what a file or a network connection holds before anyone has decided it is text. Reach for it when a program reads a format byte by byte, or builds one to send. A `Byte` is a number from 0 to 255 (`byte.value`), and `import Std (Bytes, Byte)` brings both names.

Bytes come from text with `"…".utf8`, which always works, and go back with `bytes.toText`, which is an `Option`: `None` unless the bytes are well-formed UTF-8, so the caller decides what bad input means (`bytes.toTextLossy` never fails, for a log line: each bad part becomes one U+FFFD, the replacement character, as a browser shows it, so a character cut short is one and a stray byte is one). There is no byte literal: write the text and take its `utf8`.

<!-- snippet: library.sw#bytes -->
```stitchwort
--| The line up to its line end, and what follows it.
def firstLine (input: Bytes): Option (Bytes, Bytes) := match input.find 0 "\r\n".utf8 with
  | Some at => Some (input.take at, input.drop (at + 2))
  | None => None

def request: Bytes := "GET /parcels HTTP/1.1\r\nHost: example.com\r\n\r\n".utf8

--| Whether the byte is part of a line end: a line feed or a carriage return.
def isLineEnd: Byte → Bool := matches | 10 | 13

test "a piece of the bytes, as text" :=
  Option.map (firstLine request) (found => found.fst.toText) == Some (Some "GET /parcels HTTP/1.1")
test "span cuts where a test stops passing" := (request.span (byte => byte.value != 32)).fst == "GET".utf8
test "text to bytes and back" := "né".utf8.toNats == [110, 195, 169] ∧ "né".utf8.toText == Some "né"
test "half a character is not text" := ("né".utf8.take 2).toText == None
test "concat joins the pieces once" :=
  Bytes.concat ["HTTP/1.1 ".utf8, "200".utf8, " OK\r\n".utf8] == "HTTP/1.1 200 OK\r\n".utf8
test "++ joins two" := "Host: ".utf8 ++ "example.com".utf8 == "Host: example.com".utf8
test "a number is a pattern for a byte" := (request.span (byte => ¬isLineEnd byte)).fst == "GET /parcels HTTP/1.1".utf8
test "a length as four bytes, and back" :=
  Bytes.bigEndian (width := 4) 258 == Bytes.fromNats [0, 0, 1, 2] ∧ (Bytes.fromNats [1, 2]).toNatBigEndian == 258
test "a number too big for its bytes is cut, or refused" :=
  (Bytes.bigEndian (width := 4) 4294967301).toNatBigEndian == 5
    ∧ Bytes.bigEndianExact (width := 4) 4294967301 == None
    ∧ Bytes.bigEndianExact (width := 4) 258 == Some (Bytes.fromNats [0, 0, 1, 2])
```

A number is a pattern for a byte, as in `isLineEnd`: `10` matches the byte whose value is 10, in a `match`'s arms as well (`| 10 => …`, `| _ => …`), so a reader of a format can list the bytes it cares about without going through `byte.value`. A number above 255 can't match a byte and is an error (`E-BYTE-LITERAL`). Only patterns read a number as a byte; in an expression write `Byte.wrap 10`.

To a proof a `Bytes` is its list of bytes, `bytes.toList`, and each operation is defined on that list, so the list lemmas apply; `Bytes.utf8RoundTrip` says a text's UTF-8 reads back as the text. When a program runs (native code, `--machine` and the playground) it is a piece of a shared buffer: `length`, `get`, `take`, `drop`, `slice`, `splitAt` and `uncons` take one step, and a piece shares the buffer it was cut from, so cutting a megabyte into lines copies nothing. (A piece keeps its buffer alive, except that one of at most 32 bytes from a buffer of 1,024 or more is copied.) To build a long result, make the list of its pieces and call `Bytes.concat`, which copies each byte once; `a ++ b` joins two, as it joins texts and lists (it is `Bytes.append a b`), and in a loop it copies everything so far each time. For reading a text protocol there are `split`, `endsWith`, `contains`, `trimBlanks`, `toAsciiLower`, `equalsIgnoringAsciiCase`, and `toNatDecimal (maxDigits := 19)` and `toNatHex`, which refuse more digits than you allow. A loop of your own that steps with `uncons` says `decreasing bytes.length` and cites `Bytes.unconsLength` ([chapter 7](07-recursion.md#when-the-argument-isnt-a-part-decreasing)), so it needs no fuel. Under `--js` a `Bytes` is its list, and the operations run as they are defined. For a binary format, `Bytes.bigEndian (width := 4) n` writes a number as that many bytes, most significant first, and `bytes.toNatBigEndian` reads one back; `Bytes.toNatBigEndianBigEndian` says a number that fits the width comes back, and `Bytes.bigEndianToNatBigEndian` that the bytes do. A number too big for the width loses its high bytes: what comes back is `n % 256 ^ width` (`Bytes.toNatBigEndianBigEndianMod`), so 4294967301 written in 4 bytes reads back as 5. Where that would be a wrong length on the wire, `Bytes.bigEndianExact (width := 4) n` gives an `Option`, `None` for a number that doesn't fit.

### NonEmptyList

Many lists can't be empty: the people in a group, the numbers on a line. A `NonEmptyList a` is a record of a first element and the rest, `{ head = 3, tail = [9, 4] }`, written `[3, 9, 4]` where the type says it is a `NonEmptyList`, so the functions that need a first element can't fail. `maximum`, `minimum`, `maxBy`, `minBy`, `last` and `reduce` (a fold that starts from the first element) return the value itself where `List`'s return an `Option`, and `map`, `zip`, `sort`, `reverse` and `append` return a `NonEmptyList` again. `xs.toList` goes back to a `List`, but the common queries are there already, as methods (`find`, `findMap`, `findIndex`, `count`, `any`, `all`, `contains`, `partition`, `takeWhile`, `filter`, `take`, `drop` and the rest): `robots.find reachesAnother`, not `robots.toList.find reachesAnother` (the hint `non-empty-method` suggests it, and each has a lemma such as `NonEmptyList.findToList` saying it is the `List` one on `toList`). Those that may leave nothing (`filter`, `takeWhile`, `partition`, `take`) return `List`s. To go forward, `xs.toNonEmpty` takes a list the compiler can see isn't empty (a proof `xs ≠ []`, found by `auto`), and `xs.nonEmpty` gives an `Option (NonEmptyList a)`. In a pattern, `[first, ..rest]` takes one apart (`rest` is a `List`) and covers every value, so a match needs no `[]` arm; `[]` itself is an error where a `NonEmptyList` is expected. Where nothing says the type, brackets make a `List`. `++` is for `List` and `Text`, so the joins are `append`, `appendList` and `prependList`, or brackets: `[..rings, inner]` is a `NonEmptyList` where one is expected, and `[..group, 0]` a `List` elsewhere. The library returns one wherever a list can't be empty: the parsers `Parse.many1`, `sepBy1`, `lines`, `sections`, `section` and `grid`, each group of `List.splitBy` and of `Map.groupBy`, and `Nat.digits`. Write `.toList` where a plain list is wanted.


<!-- snippet: library.sw#nonempty -->
```stitchwort
def groupAnswers: NonEmptyList (Set Char) := [['a', 'b', 'c'].toSet, ['b', 'c'].toSet, ['c', 'd'].toSet]
def numbers: NonEmptyList Nat := [3, 9, 4]

def describe: NonEmptyList Nat → Text
  | [only] => "just ${only}"
  | [first, ..rest] => "${first} and ${rest.length} more"

test "no Option" := groupAnswers.intersectAll == ['c'].toSet
test "reduce and maximum" := numbers.maximum == 9 ∧ numbers.reduce Nat.add == 16
test "map keeps it non-empty" := (numbers.map (n => n * 10)).head == 30
test "no [] arm" := describe [7] == "just 7" ∧ describe numbers == "3 and 2 more"
test "from a list" := [4, 5, 6].toNonEmpty.maximum == 6 ∧ ([]: List Nat).nonEmpty == None
```

### Vec

`Vec a n` is a list whose length `n` is part of its type. Functions that need a non-empty vector, or two of the same length, say so in their types, so `head` needs no `Option`. Its constructors are `VNil` and `VCons x rest`, and where the type says it is a `Vec`, brackets write them as for a list: `[4, 5, 6]` is `VCons 4 (VCons 5 (VCons 6 VNil))`, `[x, ..rest]` is `VCons x rest` (the spread a `Vec` too), a spread anywhere else appends with `Vec.append` (`[..u, x, ..v]` is `Vec.append u (VCons x v)`, and `[..u, ..v]` has length `n + m`, the spreads in order; a length in another order, such as `m + n`, needs `v.cast (Nat.addComm n m)`), and in a pattern `[]` and `[x, ..rest]` match `VNil` and `VCons`, so they cover a `Vec` and tell the compiler its length in each arm. The number of items must be the length the type says. Goals print a `Vec` in brackets too. A guarded item (`if c => x`) or a `for` item is refused, since the length would depend on a value: build a `List` and use `Vec.fromList`, or `v.map f`. Where nothing says the type, brackets make a `List`.

<!-- snippet: library.sw#vec -->
```stitchwort
def row: Vec Nat 3 := [4, 5, 6]

def total: Vec Nat n → Nat
  | [] => 0
  | [x, ..rest] => x + total rest

test "a Vec knows its length" := row.toList == [4, 5, 6]
test "brackets match it" := total row == 15
test "a spread anywhere appends" := ([..row, 7]: Vec Nat 4).toList == [4, 5, 6, 7]
test "head needs no Option" := row.head == 4
test "zipWith needs equal lengths" := (Vec.zipWith row row (a b => a + b)).toList == [8, 10, 12]
```

[Chapter 10](10-proofs.md) has more on types that mention values.

### Graph and InfiniteGraph

A `Graph v` is each vertex's edges, with their costs, and a list of its vertices: Dijkstra's `Graph.distances` and breadth-first `Graph.breadthFirst` find shortest paths, both proved, and `Graph.reachable` gives the set of vertices reachable from some sources. `Graph.fromEdges` builds one with nothing to prove, and `Graph.fromNeighbours` one from each vertex's neighbours at a cost of 1 each. When every edge goes both ways, `graph.components` lists the connected components, each a set of vertices, with every vertex in exactly one (`Graph.componentsOnce`) and each component the vertices reachable from any one of its own (`Graph.componentsClass`). For a graph given as a list of pairs, each edge listed once from either end, `UndirectedGraph.fromEdges edges` keeps each vertex's neighbours as a `Set` (`graph.neighbours vertex`, `graph.degree vertex`, which counts a self-loop once), builds the symmetry proof for you, and has `graph.components` with no symmetry argument; `graph.withVertices vertices` adds vertices with no edges, and `graph.toGraph` gives the finite `Graph` (every edge costing 1) for the other searches. For vertices that can be numbered densely, such as a grid's positions row by row, `graph.distances (numbering := …) sources` keeps the search's costs in arrays rather than maps, about twice as fast, with a `Numbering` that numbers them (`grid.numbering` for a grid in Aoc.Common, `Numbering.ofList` for a list of vertices) and proves three facts about its numbers: each is below the size, decodes back to its vertex, and every number below the size is some vertex's.

The vertex list is what lets those searches end. When the vertices have no bound, such as the values a calculator can show, use an `InfiniteGraph v`: each vertex's edges and nothing else, built with `InfiniteGraph.fromNeighbours` or `InfiniteGraph.fromEdges`, or from a finite graph with `graph.toInfinite`; `graph.restrictTo vertices` goes the other way, keeping the edges onto `vertices` as a finite `Graph`. Its searches end at a number of steps you give: `graph.reachableWithin sources (steps := n)` is the set of vertices at most `n` edges from the sources, and `graph.breadthFirstWithin sources (steps := n)` the fewest edges to each. `InfiniteGraph.reachableWithinIff` proves the first is exactly what `graph.ReachableWithin sources n` says: some walk of at most `n` edges ends there. When what bounds the search is how many vertices it can meet, rather than how far they are, `graph.reachableAtMost sources (vertices := n)` gives `Some` of every reachable vertex if there are at most `n`, and `None` if there are more (`InfiniteGraph.reachableAtMostSome` and `InfiniteGraph.reachableAtMostNone`); if you can list every reachable vertex in `n` places, `InfiniteGraph.reachableAtMostOfBound` proves it gives `Some`. For the cheapest walk to a goal in a graph too large to search whole, `graph.aStar sources (heuristic := h) (goal := isGoal) (expansions := n)` is A* search, and `graph.aStarTo sources (heuristic := h) target (expansions := n)` searches for one vertex: it expands first the vertices whose cost so far plus `h`'s guess at the cost left is least, and answers with an `InfiniteGraph.Search`: `Found cost`, `Unreachable` when the queue ran dry because no goal is reachable (`InfiniteGraph.aStarUnreachable` proves no walk from a source reaches a goal, whatever the heuristic), or `GaveUp` once it would expand more than `n` vertices, which says nothing about the goals (write `Found`, `Unreachable` and `GaveUp` after `import Std.InfiniteGraph.Search (Found, Unreachable, GaveUp)`). `search.orFail "no goal" "gave up"` is the cost, or a `Fail` with the message for the way it ended. A cost it returns is always some walk's (`InfiniteGraph.aStarSound`), and when the heuristic is consistent, dropping by no more than an edge costs along each edge and 0 at the goals, it is the least of any walk's (`InfiniteGraph.aStarShortest`, which says `graph.LeastCost sources isGoal cost`). On a grid at a cost of 1 a step, the Manhattan distance to the target is consistent; `heuristic := _ => 0` makes it Dijkstra's search. To get the walk as well, `graph.aStarPath sources (heuristic := h) (goal := isGoal) (expansions := n)` (and `aStarPathTo` for one vertex) answers `Found (path, cost)`, the vertices from a source to a goal, and is `Unreachable` or `GaveUp` exactly when `aStar` is, with the same cost (`InfiniteGraph.aStarPathAgrees`); `InfiniteGraph.aStarPathSound` proves the path's steps are a walk from a source to a goal that costs `cost`. A limit can be justified rather than guessed: `graph.Bounded sources n` says at most `n` different vertices are reachable, proved with `InfiniteGraph.boundedOfListed` from a list that covers them, or with `InfiniteGraph.boundedOfInvariant` from a property that holds at the sources, is kept by every edge and has at most `n` values (`List.AtMost`, built up with `List.atMostPairs` and `List.atMostLists` for states that are tuples or lists). Then `InfiniteGraph.aStarOfBound` proves that A* with a consistent heuristic and `expansions := n` never returns `GaveUp`, since it expands each vertex at most once (`InfiniteGraph.aStarGaveUp`), and `InfiniteGraph.reachableAtMostOfBounded` that `reachableAtMost sources (vertices := n)` gives `Some`. Only the number is passed when the program runs; the bound's proof is erased. With the proofs in hand, drop the give-up case altogether: `graph.aStarBounded sources (heuristic := h) (goal := isGoal) (vertices := n) consistent bounded` returns an `Option Nat` with no `GaveUp`, whose `Some cost` is the least cost (`InfiniteGraph.aStarBoundedSpec`, an `↔` with `graph.LeastCost sources isGoal cost`) and whose `None` means no goal is reachable (`InfiniteGraph.aStarBoundedNone`); `graph.aStarBoundedTo` is the same for one target vertex. `graph.reachableBounded sources n bounded` likewise returns the `Set` of reachable vertices itself, not an `Option`, and `InfiniteGraph.reachableBoundedMem` says `vertex ∈ set` exactly when `graph.Reachable sources vertex`. The heuristic `_ => 0` is consistent for any goal (`InfiniteGraph.consistentZero`). The proofs cost nothing at run time, so these do what `aStar` and `reachableAtMost` do; `option.get some` (`Option.get`) is the same idea for any `Option` you can prove is not `None`.

<!-- snippet: library.sw#graphs -->
```stitchwort
-- Values a calculator shows after button presses, from 0: unbounded, so no vertex list.
def presses: InfiniteGraph Nat := InfiniteGraph.fromNeighbours (value => [value + 1, value * 3])

test "within two presses" := (presses.reachableWithin [0] (steps := 2)).toList == [0, 1, 2, 3]
test "fewest presses" := (presses.breadthFirstWithin [1] (steps := 2)).get 9 == Some 2

-- A* to one value, expanding at most 1,000: no heuristic, so it is Dijkstra's search.
test "fewest presses to 30" := presses.aStarTo [0] (heuristic := _ => 0) 30 (expansions := 1000) == Found 5
test "gives up when 30 is too far" := presses.aStarTo [0] (heuristic := _ => 0) 30 (expansions := 3) == GaveUp

-- Halving and counting down from 4 meets five values in all.
def halving: InfiniteGraph Nat := InfiniteGraph.fromNeighbours (n => if n == 0 then [] else [n / 2, n - 1])

test "all of them" := (halving.reachableAtMost [4] (vertices := 5)).map .toList == Some [0, 1, 2, 3, 4]
test "too many" := (halving.reachableAtMost [4] (vertices := 4)).isNone

-- A finite graph lists its vertices, so a search needs no limit.
def ring: Graph Nat := Graph.fromNeighbours (n => [(n + 1) % 5]) (0 ..< 5)

test "around the ring" := (ring.reachable [3]).toList == [0, 1, 2, 3, 4]
test "or within a limit" := (ring.toInfinite.reachableWithin [3] (steps := 1)).toList == [3, 4]

-- Roads that go both ways, 0-1-2 and 3-4: the connected components.
def roads: Graph Nat := Graph.fromNeighbours (n => [n + 1, n - 1].filter (m => m / 3 == n / 3 && m != n)) (0 ..< 5)

test "two islands" := roads.components.map .toList == [[0, 1, 2], [3, 4]]

-- The calculator on a screen showing 0 to 9: the presses that stay on it.
test "on a small screen" := ((presses.restrictTo (0 ..< 10)).reachable [0]).toList == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
-- Links that go both ways, each listed once from either end: no symmetry to prove.
def links: UndirectedGraph Nat := UndirectedGraph.fromEdges [(1, 2), (3, 2), (4, 5)]

test "neighbours and degree" := (links.neighbours 2).toList == [1, 3] ∧ links.degree 2 == 2
test "components of links" := links.components.map .toList == [[1, 2, 3], [4, 5]]
```

The library also has `Fin n` (positions below `n`), `Mod n` (wrap-around arithmetic), `Float`, `Each` (search, [chapter 8](08-abilities.md)), `Parse` (parsing text into your own types, also chapter 8) and `Nat.partitionPoint` (binary search for where a test starts failing, as Rust's `partition_point`).

### JSON

`Std.Json` reads and writes JSON. `Json.parse text` gives a `Json` value (`JNull`, `JBool`, `JNumber`, `JText`, `JList`, `JObject`) or a `Json.Error` with the line and column, and `json.toText` writes one. A number is kept as it was written, never as a float: `1.250` is read as 1250 thousandths and written `1.250` again. Programs rarely touch `Json` values, though: mark a type `@[json]` and `Json.encodeText value` and `Json.decodeText text` convert it, with no conversion code to write or keep in step with the type.

<!-- snippet: json.sw -->
```stitchwort
import Std (Bool, Instant, Json, List, Nat, Option, Result, SafeNat, Text)

@[json]
type Weight = { grams: SafeNat, ok: 0 < grams.value ∧ grams.value ≤ 30000 }

@[json]
type Parcel = {
  @[json.name "post_code"] postcode: Text,
  weight: Weight,
  fragile: Bool := False,
  note: Option Text
}

@[json]
type Speed = | @[json.name "express"] Express | @[json.name "standard"] Standard

@[json, json.names "snake_case"]
type Delay = | BadWeather | NoDriver | @[json.other] Other (word: Text)

@[json, json.tag "kind"]
type Event =
  | @[json.name "booked"] Booked (parcel: Parcel)
  | Collected (depot: Text)
  | Counted (@[json.text] parcels: Nat)

@[json]
type Scan = {
  @[json.as Json.seconds] at: Instant,
  @[json.either] shelf: SafeNat
}

def read (body: Text): Result Event Json.Error := Json.decodeText body

test "written" :=
  Json.encodeText (Collected "Lairg") == "{\"kind\":\"Collected\",\"depot\":\"Lairg\"}"
    ∧ Json.encodeText (Counted 18446744073709551616) == "{\"kind\":\"Counted\",\"parcels\":\"18446744073709551616\"}"

test "one of a few words" :=
  Json.encodeText Express == "\"express\""
    ∧ (Json.decodeText "\"slow\"": Result Speed Json.Error).mapError (.message)
      == Err "expected \"express\" or \"standard\", found \"slow\""

test "names in one style, and a word that isn't known" :=
  [BadWeather, Other "strike"].map Json.encodeText == ["\"bad_weather\"", "\"strike\""]
    ∧ (Json.decodeText "\"strike\"": Result Delay Json.Error) == Ok (Other "strike")

test "read, with the default and the proof found again" :=
  (read "{\"kind\":\"booked\",\"parcel\":{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":250}}}").map Json.encodeText
    == Ok "{\"kind\":\"booked\",\"parcel\":{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":250},\"fragile\":false}}"

test "a time in seconds, and a number in quotes or not" :=
  (Json.decodeText "{\"at\":1680800504,\"shelf\":\"12\"}": Result Scan Json.Error).map Json.encodeText
    == Ok "{\"at\":1680800504,\"shelf\":12}"

test "what is wrong, and where" :=
  ((read "{\"kind\":\"booked\",\"parcel\":{\"post_code\":7,\"weight\":{\"grams\":250}}}").map Json.encodeText).mapError
    (.message)
    == Err "parcel.post_code: expected text, found 7"

test "the form, to pin in a test" :=
  Json.outline Parcel == "{post_code: Text, weight: {grams: SafeNat}, fragile?: Bool, note?: Text}"
```

A record is an object with a key per field, and a type with constructors an object whose `tag` key says which constructor it is. A type whose constructors all have no fields, such as `Speed`, is plain text: the constructor's name. `@[json.name "…"]` gives a field or a constructor another name in JSON, and `@[json.tag "…"]` the tag's key. When every name differs in the same way, say so once, before the type: `@[json, json.names "snake_case"]` writes a field `createdAt` as `created_at` and `Delay`'s `BadWeather` as `bad_weather`, and a `@[json.name "…"]` inside still wins. The other styles are `"camelCase"`, `"PascalCase"`, `"SCREAMING_SNAKE_CASE"` and `"kebab-case"`. A word that isn't one of the type's is refused. For somebody else's list of words, which may grow, add a constructor for the rest, as `Delay` has: `@[json.other] Other (word: Text)` reads any other word, keeps it, and is written as it. With `@[json.tag "…"]` a type like `Speed` is an object too, `{"kind":"express"}`. (For words that a database column or an address uses as well, see [chapter 12](12-write-a-service.md#the-types-that-cross-the-wire), and for a type with a constructor for the rest [chapter 14](14-a-service-with-a-database.md#a-column-of-a-few-words).) An `Option` field is left out when it is `None`, a field with a default may be missing (so an `Option` field with a default writes its `None` as `null`), and keys the type doesn't know are skipped, so a service can add a field without breaking its readers. `Weight`'s proof field isn't written: reading a weight checks `0 < grams.value ∧ grams.value ≤ 30000` again and refuses a value that fails it, so a `Parcel` read from the network is as trustworthy as one built in the program. A decode error says where: `error.message` is `parcel.post_code: expected text, found 7`. In a log, `error.shown` is the same with `***` for what came from the text. The keys that a type skips are listed by `Json.unread Parcel text`, which is how a test finds a name you have misspelt ([chapter 12](12-write-a-service.md#testing-the-calls)). `Json.outline Parcel` is the type's JSON form as text, to pin in a test so a change to what the service speaks shows up in review.

Marked types may hold themselves and each other, directly and in `List` and `Option`: a `Folder` with a `List File` and a `File` with an `Option Folder` are both just marked.

Only marked types convert. A field whose type isn't marked (and has no `Json.Codec` written by hand) is an error at the field, `E-MARK-FIELD`, which names the type. A plain `Nat` or `Int` is refused too, because it can be any size and most JSON readers keep numbers as floats, exact only up to 2^53: use `SafeNat` or `SafeInt`, which stay inside that, or say how the field is written, `@[json.text]` (as `"18446744073709551616"`) or `@[json.digits]` (as a number with every digit). The attribute goes for the numbers inside the field's type too: `@[json.digits] counts: List Nat`.

Other people's services write some values in a way of their own, and an attribute on the field says so, as `Scan` has. `@[json.as Json.seconds] at: Instant` names the codec the field is written and read with: `Json.seconds` and `Json.millis` are an `Instant` as a whole number since the start of 1970, where without the attribute it is text such as `"2026-12-24T14:08:01Z"`. Any `Json.Codec` for the field's type will do, one of your own (made with `Json.Codec.via`, say) included, and in a `List Instant` or an `Option Instant` it is used for each `Instant`. Seconds leave out the part of a second, so only a time on a whole second is read back as it was. `@[json.either] shelf: SafeNat` reads the number in quotes or not, `12` or `"12"`, and writes `12`. A `new` type's value has no name to write these before, so they go before the type: `@[json, json.either] type OrderId = new SafeNat`.

In a codec of your own, `Json.Codec.via` takes a function that gives `Err "why"`. Whoever sent the JSON sees those words, and a log doesn't, because they may quote what was sent. `Json.Codec.viaExplained` takes one that gives a `Json.Error`, for a codec that decodes a part itself, `Json.decode json`, and should keep its error (`customer.id: expected text, found 7`), or that has words fit for a log, `Json.Error.own "a level is 0 or 1"`. An `Option` of the type is `None` for `null`, with nothing written for it. The full rules are in `docs/syntax.md`, "Attributes".
