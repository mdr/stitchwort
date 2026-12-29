# 7. Recursion and termination

Stitchwort has no loops; repetition is recursion, and the library's functions (`map`, `foldLeft`, `sum`, …) cover the common cases. Every function must finish, unless its type says it may not. The compiler checks this, because a proof is only meaningful if the functions it talks about return: a "proof" that loops forever would prove anything.

Most recursion is checked without any help. When it isn't, you say why the function finishes, or mark it `Partial`.

## Structural recursion

A recursive call on a part of an argument, such as the tail of a list or the `n` in `Succ n`, is accepted as it is. Each call gets a smaller piece, and the pieces run out:

<!-- snippet: recursion.sw#structural -->
```stitchwort
def length: List a → Nat
  | [] => 0
  | [_, ..rest] => 1 + length rest

def factorial: Nat → Nat
  | 0 => 1
  | Succ n => Succ n * factorial n

test "structural" := length [1, 2, 3] == 3 ∧ factorial 5 == 120
```

`Succ n` is the pattern for a number that is one more than `n`, so it matches any `Nat` but 0. (`Zero` and `Succ` are `Nat`'s two constructors; number literals stand for them.)

Extra parameters can change freely, as long as one argument shrinks. An accumulator is the usual case:

<!-- snippet: recursion.sw#accumulator -->
```stitchwort
def reverseOnto (done: List a): List a → List a
  | [] => done
  | [x, ..rest] => reverseOnto [x, ..done] rest

test "an accumulator" := reverseOnto [] [1, 2, 3] == [3, 2, 1]
```

Trees work the same way: `left` and `right` are parts of the `Node`.

<!-- snippet: recursion.sw#trees -->
```stitchwort
type Tree = | Leaf | Node (left: Tree) (value: Nat) (right: Tree)

def Tree.insert (tree: Tree) (value: Nat): Tree := match tree with
  | Leaf => Node Leaf value Leaf
  | Node left here right =>
    if value < here then Node (left.insert value) here right else Node left here (right.insert value)

def Tree.toList: Tree → List Nat
  | Leaf => []
  | Node left value right => left.toList ++ [value] ++ right.toList

def treeSort (values: List Nat): List Nat := values.foldLeft Leaf Tree.insert |> .toList

test "tree sort" := treeSort [5, 2, 8, 1] == [1, 2, 5, 8]
```

A text works the same way. In a prefix pattern, `rest` is the text of the characters after the start, so recursion on it is structural as written:

<!-- snippet: recursion.sw#text-rest -->
```stitchwort
def leadingDashes: Text → Nat
  | "-" ++ rest => 1 + leadingDashes rest
  | _ => 0

test "text rest" := leadingDashes "--verbose" == 2
```

Behind the scenes a text is a constructor with a single field, its list of characters, and such a constructor counts as smaller when what's inside it is a part of what it held in the pattern. One-field records work the same way. The one field must be data, not a proof, and the part must be reached through fields of data: a proof is the same value whatever is inside it, so shrinking what's in one doesn't make anything smaller.

## When the argument isn't a part: `decreasing`

Halving a number isn't recursion on a part of it, so the compiler can't see that it finishes:

<!-- snippet: errors/termination.sw -->
```stitchwort
def halvings (n: Nat): Nat := if n ≤ 1 then 0 else 1 + halvings (n / 2)
```

<!-- output: check errors/termination.sw -->
```text
[E-TERMINATION] Error: can't show that `halvings` terminates
   ╭─[ errors/termination.sw:1:56 ]
   │
 1 │ def halvings (n: Nat): Nat := if n ≤ 1 then 0 else 1 + halvings (n / 2)
   │                                                        ────────┬───────
   │                                                                ╰───────── this recursive call might not terminate: no argument is known to be smaller
   │
   │ Note 1: however the recursive calls are repeated, some argument must get smaller (a part of a pattern-matched constructor); an argument passed on unchanged, or rebuilt from its own pattern, is no smaller
   │
   │ Note 2: non-terminating definitions are rejected. In order of preference: a `decreasing` measure; a `fuel: Nat` argument computed from a real bound, with a proof it is enough; fuel that fails explicitly when it runs out; `{Partial}` in the result type only for a process meant to go on indefinitely or whose termination can't be proved
───╯
1 error: in `halvings`
```

`decreasing e` after the result type names a number `e`, made from the parameters, that gets smaller at every recursive call. Each call then needs a proof that it does. The compiler looks for one itself, from the facts in scope, and tries `arithmetic` ([chapter 10](10-proofs.md)), which proves most arithmetic facts. Here the `else` branch knows `n` isn't below 10, which is enough for `n / 10 < n`:

<!-- snippet: recursion.sw#decreasing -->
```stitchwort
def digits (n: Nat): List Nat
    decreasing n
:=
  if n < 10 then [n] else digits (n / 10) ++ [n % 10]

test "decreasing" := digits 2025 == [2, 0, 2, 5]
```

When the compiler can't find a proof, it says which fact it needs. Here `n - step < n` is false when `step` is 0:

<!-- snippet: errors/decreasing.sw -->
```stitchwort
def countDown (n step: Nat): Nat
    decreasing n
:=
  if n ≤ 0 then 0 else 1 + countDown (n - step) step
```

<!-- output: check errors/decreasing.sw -->
```text
[E-DECREASING] Error: can't show `n - step < n` here, which `decreasing n` needs for this call
   ╭─[ errors/decreasing.sw:4:28 ]
   │
 4 │   if n ≤ 0 then 0 else 1 + countDown (n - step) step
   │                            ────────────┬────────────
   │                                        ╰────────────── this recursive call
   │
   │ Note: give a proof with `[decreasing := …]`, or test it with `if n - step < n then … else …`
───╯
1 error: in `countDown`
```

The message shows the fact as you wrote it. The note gives the usual fix: test the fact with an `if`. In a definition with `decreasing`, an `if` puts its condition in scope for the recursive calls under it, true in the `then` branch and false in the `else`, and the call finds it there. The test needs no name; `if h: … then … else …` still works when a proof needs `h` itself. Euclid's algorithm needs this: `a % b < b` holds only when `b` isn't 0, and for a variable `b` a recursive call doesn't look for that by itself. The test puts the fact in scope:

<!-- snippet: recursion.sw#gcd -->
```stitchwort
def gcd (a b: Nat): Nat
    decreasing b
:=
  if a % b < b then gcd b (a % b) else a

test "gcd" := gcd 84 36 == 12
```

Here the `else` runs only when `b` is 0 (`a % 0` is `a`, [chapter 2](02-values-and-definitions.md#dividing-by-zero)), where `gcd a 0` is `a` anyway; the test is there to give the compiler the fact. Testing `b != 0` instead works if the call asks for the proof, `gcd b (a % b) [decreasing := arithmetic]`. Proofs about `gcd` see the `if` as written, without the fact it gave the call.

The fact comes from a check that fails as well. An `if` line whose branch fails ([chapter 8](08-abilities.md#failing-fail-and-abort)) leaves the function when its condition holds, so the lines below it know the condition is false, just as an `else` branch would; here that is `rounds ≠ 0`, so `rounds - 1 < rounds`:

<!-- snippet: recursion.sw#countdown-check -->
```stitchwort
def countdown (rounds acc: Nat): {Fail} Nat
    decreasing rounds
:=
  if rounds == 0 then Fail.fail "ran out"
  let next := acc + 1
  if next > 10 then next else countdown (rounds - 1) next

test "countdown" := Fail.toOption (() => countdown 20 0) == Some 11
```

A branch that can return, such as `Fail.ensure` (which returns `()`), doesn't leave: the lines below run either way and know nothing new, and a recursive call there gets an `E-DECREASING` that points at the `if` line and says so.

A `match` does the same for its arms: a recursive call in one has the `match`'s equation in scope, here `set.popMin = Some (least, rest)`. `arithmetic` can't read that one, but the library's `Set.sizePopMin` turns it into `rest.size < set.size`, so the `match` names it, `found:`, to pass it to the lemma:

<!-- snippet: recursion.sw#match-fact -->
```stitchwort
def total (set: Set Nat): Nat
    decreasing set.size
:=
  match found: set.popMin with
    | None => 0
    | Some (least, rest) => least + total rest [decreasing := Set.sizePopMin set least rest found]

test "total" := total [3, 1, 2].toSet == 6
```

An equation `arithmetic` can read needs no name: with `decreasing n - k`, `match n - k with | Zero => k | Succ j => countUp n (k + 1)` is proved from `n - k = Succ j`. Either way, proofs about `total` see `match set.popMin with` as written, without the equation, and can match on `set.popMin` themselves.

A `match` on a recursive call itself, `match found: total rest with`, can't have its equation used yet: a proof that uses `found` is an `E-DECREASING` error. Match on the call without using the equation, or move the `match` into a separate function that takes the call's result as a parameter.

A proof can also be given directly, as `[decreasing := proof]` after the call. With a pair of measures, `decreasing (m, n)`, each call makes `m` smaller, or keeps `m` and makes `n` smaller, as in Ackermann's function, whose calls `arithmetic` proves:

<!-- snippet: recursion.sw#lexicographic -->
```stitchwort
def ackermann (m n: Nat): Nat
    decreasing (m, n)
:=
  match m, n with
    | Zero, n => n + 1
    | Succ k, Zero => ackermann k 1
    | Succ k, Succ j => ackermann k (ackermann (Succ k) j)

test "ackermann" := ackermann 2 3 == 9
```

A measure can have three or four parts, `decreasing (a, b, c)`: each call makes the first part that changes smaller, and the parts after it may grow. Here the minutes start again at 59 when the hour drops, and the guards give each call its proof:

<!-- snippet: recursion.sw#lexicographic-triple -->
```stitchwort
def minutesLeft (days hours minutes: Nat): Nat
    decreasing (days, hours, minutes)
:=
  if fewerMinutes: minutes - 1 < minutes then 1 + minutesLeft days hours (minutes - 1)
  else if fewerHours: hours - 1 < hours then 1 + minutesLeft days (hours - 1) 59
  else if fewerDays: days - 1 < days then 1 + minutesLeft (days - 1) 23 59
  else 0

test "minutesLeft" := minutesLeft 0 2 30 == 150 ∧ minutesLeft 1 0 0 == 1440
```

Written out, a call's proof names the part that got smaller, after a `byComputing` for each part before it that stayed the same: `[decreasing := Nat.LexLess3.Third byComputing byComputing fewerMinutes]`.

A function with an ability ([chapter 8](08-abilities.md)) uses `decreasing` the same way. Its recursive calls can come one after another, each in a `let`, and each still sees the facts in scope where it is written, here `fewer`, which the library's `Set.removeSmaller` gives from `present`:

<!-- snippet: recursion.sw#abilities -->
```stitchwort
def paths (unvisited: Set Nat) (n: Nat): {Fail} Nat
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    let a := paths (unvisited.remove n) (n + 1)
    let b := paths (unvisited.remove n) (n + 2)
    a + b
  else if n > 10 then Fail.fail "off the map"
  else 1

test "abilities" := Fail.toOption (() => paths [1, 2, 3].toSet 1) == Some 5
```

A proof can be passed by name there too, `paths (unvisited.remove n) (n + 1) [decreasing := Set.removeSmaller unvisited n present]`, and a recursive call can be written with a dot.

A function with `decreasing` runs and tests like any other. For proofs about it, the compiler generates `f.unfold`, the equation that unfolds one step ([syntax.md, `decreasing`](../syntax.md#decreasing)).

## Mutual recursion

Definitions can call each other, in any order in the file. Their termination is checked together:

<!-- snippet: recursion.sw#mutual -->
```stitchwort
def isEven: Nat → Bool
  | 0 => True
  | Succ n => isOdd n

def isOdd: Nat → Bool
  | 0 => False
  | Succ n => isEven n

test "mutual recursion" := isEven 10 ∧ isOdd 7
```

A clause lambda fed a parameter, `tree |> matches | Node _ kids => forestOk kids`, counts as a `match` on that parameter: `kids` is seen as a part of `tree`, as in `match tree with`.

Types can refer to each other too. They are declared one after the other, and checked together, with the same parameters. A function over them is a pair of mutually recursive functions:

<!-- snippet: recursion.sw#mutual-types -->
```stitchwort
type Rose = | Branch (label: Nat) (kids: Roses)

type Roses = | RNil | RCons (first: Rose) (rest: Roses)

def Rose.total: Rose → Nat
  | Branch label kids => label + Roses.total kids

def Roses.total: Roses → Nat
  | RNil => 0
  | RCons first rest => Rose.total first + Roses.total rest

test "types that refer to each other" := Rose.total (Branch 1 (RCons (Branch 2 RNil) (RCons (Branch 3 RNil) RNil))) == 6
```

## Recursion through a container

A type may also contain itself inside a container, such as a list: a packet is a number or a list of packets. The recursive call is then on an element of the list, which isn't an argument's direct part, so the function names a measure with `decreasing`. For such a type `Packet` the compiler generates `Packet.size`, the number of constructors in a value, and `items.attach` pairs each element with the proof that it came from `items`, from which the call is seen to be smaller with nothing more to write:

<!-- snippet: recursion.sw#nested -->
```stitchwort
type Packet = | Number (value: Nat) | Packets (items: List Packet)

def Packet.depth (packet: Packet): Nat
    decreasing Packet.size packet
:=
  match packet with
    | Number n => 0
    | Packets items => 1 + (items.attach.map (e => Packet.depth e.value) |> .foldLeft 0 Nat.max)

test "depth" := Packet.depth (Packets [Number 1, Packets [Number 2, Packets [Number 3]], Packets []]) == 3
```

What an `Option` holds needs no measure: a pattern can name it, so the call is on a part of the argument:

<!-- snippet: recursion.sw#optional -->
```stitchwort
type Step = { cost: Nat, next: Option Step }

def Step.total (step: Step): Nat := match step with
  | { cost, next = Some rest } => cost + Step.total rest
  | { cost, next = None } => cost

test "steps" := Step.total { cost = 2, next = Some { cost = 3, next = None } } == 5
```

With `step.next.map (.total)` in its place the function is refused, and the message gives a `match` to write.

A list of pairs, such as the fields of a JSON object, has no `attach` that says a pair's value is smaller. A second function takes the list apart by patterns; the two call each other, each on a part of what it was given, so neither needs a measure:

<!-- snippet: recursion.sw#pairs -->
```stitchwort
type Json = | Amount (value: Nat) | Object (fields: List (Text, Json))

def Json.total (json: Json): Nat := match json with
  | Amount value => value
  | Object fields => Json.totalOf fields

def Json.totalOf (parts: List (Text, Json)): Nat := match parts with
  | [] => 0
  | [(_, part), ..rest] => Json.total part + Json.totalOf rest

test "fields" := Json.total (Object [("a", Amount 1), ("b", Object [("c", Amount 2)])]) == 3
```

The same goes for a list in a type with a field of its own called `size`, as there is no other `size` then. The compiler also generates an induction principle, `Packet.induct`, for proofs ([chapter 10](10-proofs.md)). [syntax.md](../syntax.md#declaration-order) has the rules and their limits.

For a list, without the measure or with a plain `items.map`, the function is refused (`E-TERMINATION`), and the message gives the measure and the `attach` to write. The list may be one that a pattern names, as `items` is here, or, for a record, a field read with a dot, `node.kids.attach`. An `Array` field does as well, with `items.toList.attach`, and so does a list in an `Option`, once a `match` has named it.

## Asking for a loop: `@[tailrec]`

A call is a **tail call** when its result is the function's result, with nothing left to do once it returns. A function whose recursive calls are all tail calls can run as a loop, with no frame kept per call, so it works through a list of any length. `@[tailrec]` on the line before a `def` (also an `export def` or a local `def`) asks the compiler to check that, and to guarantee the loop: `stitchwort run` and `--native` already reuse the frame for every tail call, and a marked definition becomes a `for (;;)` loop in JavaScript. It changes no term, so no hash changes and proofs are unaffected.

<!-- snippet: recursion.sw#tailrec -->
```stitchwort
@[tailrec]
def sumFrom (total: Nat): List Nat → Nat
  | [] => total
  | [x, ..rest] => sumFrom (total + x) rest

test "a loop" := sumFrom 0 [1, 2, 3] == 6
```

The running total is carried down in an argument, as in `reverseOnto` above. A call counts as a tail call through the arms of a `match`, both branches of an `if`, the right side of `∧` and `∨`, and the body of a `let`. If a call is anywhere else, the attribute is an error that says where:

<!-- snippet: errors/tailrec.sw -->
```stitchwort
import Std (List, Nat)

@[tailrec]
def total: List Nat → Nat
  | [] => 0
  | [x, ..xs] => x + total xs
```

<!-- output: check errors/tailrec.sw -->
```text
[E-TAILREC] Error: `total` is marked @[tailrec], but a recursive call isn't in tail position
   ╭─[ errors/tailrec.sw:6:22 ]
   │
 6 │   | [x, ..xs] => x + total xs
   │                      ────┬───
   │                          ╰───── its result is an operand of `+`, which runs after it returns
   │
   │ Note 1: a call is in tail position when its result is the function's result, with nothing left to do after it returns; then each call is a turn of a loop, not a new frame
   │
   │ Note 2: to use the result, carry it along in an extra parameter (an accumulator) that the call updates
───╯
1 error: in `total`
```

The same is said of a call that is an argument (`Nat.max x (biggest xs)`), a `let`'s value used afterwards, a constructor's field, a condition, a scrutinee, or the inside of a lambda. A `@[tailrec]` on a function that never calls itself is an error too, which catches a mark left behind when the recursion moved into a helper. The attribute is for `def`s only; on a theorem, an instance or a test it is `E-ATTRIBUTE`. A call to another function of a mutually recursive group that calls this one back is refused as well, for now. [syntax.md](../syntax.md#attributes) has the full list of what counts.

## Infinite streams

A `Stream a` is an infinite sequence of values, with no end to recurse towards. Streams belong in this chapter because reading one is recursion with no part to shrink to: you read the `head`, recurse on the `tail`, and count down a number you carry, so the function finishes.

`Stream.iterate` repeats a step from a first value, `Stream.unfold` runs a step that gives a value and the next state, and `Stream.repeat` is one value forever:

<!-- snippet: streams.sw#build -->
```stitchwort
def powers: Stream Nat := Stream.iterate (* 2) 1

def fibs: Stream Nat := Stream.unfold (p => (p.fst, (p.snd, p.fst + p.snd))) (0, 1)

def sevens: Stream Nat := Stream.repeat 7

test "building streams" :=
  powers.take 5 == [1, 2, 4, 8, 16] ∧ fibs.take 8 == [0, 1, 1, 2, 3, 5, 8, 13] ∧ sevens.take 3 == [7, 7, 7]
```

The natural way to read a stream is to look at `s.head` and recurse on `s.tail`, as over a list. The `fuel` and `count` parameters are what shrink (`firstWhere` gives up with `None` when its fuel runs out, as the [rule on fuel](#fuel-and-when-to-use-it) asks):

<!-- snippet: streams.sw#head-tail -->
```stitchwort
def firstWhere (s: Stream a) (p: a → Bool) (fuel: Nat): Option a := match fuel with
  | Zero => None
  | Succ k => if p s.head then Some s.head else firstWhere s.tail p k

def sumFirst (s: Stream Nat) (count total: Nat): Nat := match count with
  | Zero => total
  | Succ k => sumFirst s.tail k (total + s.head)

test "head and tail" :=
  firstWhere powers (n => n > 100) 20 == Some 128 ∧ sumFirst (Stream.iterate (+ 1) 0) 20000 0 == 199990000
```

The loop is as fast as the list version: a stream remembers where its reader has got to, so each `tail` costs a few steps, and the sum of 20,000 values above runs in a fraction of a second. What is slow is `s.at n`, the value at position `n`, which may take `n` steps every time; use it for one value, not to read many in turn.

You rarely need to write the loop yourself. `take n` is the first `n` values as a list, `find n p` is the first of them satisfying `p` (an `Option`, as `firstWhere`), and `fold n init f` folds them; `zipWith`, `scan`, `drop`, `interleave` and `fromFn` build other streams from them:

<!-- snippet: streams.sw#take-find -->
```stitchwort
test "take and find" :=
  fibs.take 5 == [0, 1, 1, 2, 3]
    ∧ fibs.find 50 (n => n > 1000) == Some 1597
    ∧ fibs.find 5 (n => n > 1000) == None
    ∧ powers.fold 4 0 (+) == 15
```

Puzzles often ask when a sequence of states first repeats. `findRepeat n` reads the first `n` values once, remembering what it has seen in a `Map` (so the values need an `Ord`), and gives the repeat, a record of the `value`, the position it was `first` at and the position it is `again` at, or `None`. `findIndex n p` is the position of the first value satisfying `p`, and `foldUntil n init f stop` folds values until the accumulator satisfies `stop`, giving the accumulator and how many values it folded. Each reads the stream once, so a slow step is run once per value:

<!-- snippet: streams.sw#find-repeat -->
```stitchwort
def squares: Stream Nat := Stream.iterate (n => (n * n + 1) % 7) 0

test "find a repeat" :=
  squares.take 6 == [0, 1, 2, 5, 5, 5]
    ∧ squares.findRepeat 100 == Some { value = 5, first = 3, again = 4 }
    ∧ (Stream.iterate (+ 1) 0).findRepeat 100 == None
    ∧ (Stream.iterate (+ 1) 1).foldUntil 100 0 (+) (total => total > 20) == (21, 6)
```

`Stream.cycle xs` repeats a non-empty list's elements forever, each value in constant time. With `scan` and `findRepeat` it answers the puzzle of running totals that revisit a value: the changes +1, -2, +3, +1, applied over and over, first reach a total twice at 2:

<!-- snippet: streams.sw#cycle -->
```stitchwort
-- Frequency changes +1, -2, +3, +1, repeated forever: the running totals first reach a value twice at 2.
def changes: NonEmptyList Int := [1, -2, 3, 1]

test "cycle a list" :=
  (Stream.cycle [1, 2, 3]).take 7 == [1, 2, 3, 1, 2, 3, 1]
    ∧ (Stream.cycle changes |> .scan 0 (+) |> .findRepeat 100 |> .map .value) == Some 2
```

Two streams with the same value at every position are equal, `Stream.ext`; that is how laws about streams are proved. Chapter 10 teaches proofs; this one says that mapping twice is mapping once with both steps, by comparing the value at each position, which computes:

<!-- snippet: streams.sw#proof -->
```stitchwort
theorem mapMap ∀ (s: Stream a) (f: a → b) (g: b → c): (s.map f).map g = s.map (x => g (f x)) :=
  Stream.ext ((s.map f).map g) (s.map (x => g (f x))) (n => byComputing)
```

For laws about `head` and `tail`, `Stream.bisim` proves two streams equal from a relation that `head` and `tail` keep, and `Stream.bisimOn` does so for two functions of a shared seed. The laws hold with no axiom beyond `Quot.sound` (proposals/streams-head-tail.md).

## `Partial`: functions that may not finish

Some functions have no known reason to finish, such as the Collatz sequence. Mark them `Partial`. `Partial` is written in the type like an ability ([chapter 8](08-abilities.md)), and everything that calls a partial function must say `Partial` too. It is part of the language, so unlike `IO` it needs no import:

<!-- snippet: partial.sw -->
```stitchwort
-- Chapter 7: a function that may not finish says so with `Partial`.
import Std (IO, Nat)

def collatzSteps: Nat → {Partial} Nat
  | 0 => 0
  | 1 => 0
  | n => 1 + collatzSteps (if n % 2 == 0 then n / 2 else 3 * n + 1)

def main(): {IO, Partial} () := IO.print "27 takes ${collatzSteps 27} steps"
```

<!-- output: run partial.sw -->
```text
27 takes 111 steps
```

Only `stitchwort run`, `stitchwort test` and the playground run partial code; the type checker never does. A function whose only ability is `Partial` runs about as fast as the same function written with fuel, and its recursion has the same depth limit as any other ([chapter 11](11-running-and-shipping.md)): a partial recursion that never ends and isn't a tail call stops with "recursed more deeply than allowed", naming the function, while one that is a tail call runs until you stop it. A test can call `collatzSteps` like any other function, with nothing extra to write:

<!-- snippet: partial-test.sw -->
```stitchwort
def collatzSteps: Nat → {Partial} Nat
  | 0 => 0
  | 1 => 0
  | n => 1 + collatzSteps (if n % 2 == 0 then n / 2 else 3 * n + 1)

test "27 takes 111 steps" := collatzSteps 27 == 111
```

<!-- output: test partial-test.sw -->
```text
  ✓ 27 takes 111 steps  ran
1 test(s): 1 passed, 0 failed (0 from the cache)
```

Tests are runtime checks ([chapter 9](09-testing.md)), so `stitchwort test` runs this one as `stitchwort run` runs a partial `main`. If a test like this never finished, that would be a bug in the test or the code, and you'd stop it as you'd stop a program that hangs.

Library functions that take a callback can be given a partial one. `List.map` is partial exactly when its callback is, so the caller says `Partial` and nothing else changes; there's no separate partial `map` to write:

<!-- snippet: partial-map.sw -->
```stitchwort
-- Chapter 7: `List.map` with a partial callback is partial too.
import Std (IO, List, Nat)

def collatzSteps: Nat → {Partial} Nat
  | 0 => 0
  | 1 => 0
  | n => 1 + collatzSteps (if n % 2 == 0 then n / 2 else 3 * n + 1)

def stepsOfAll (numbers: List Nat): {Partial} List Nat := List.map numbers collatzSteps

def main(): {IO, Partial} () := IO.print "steps: ${stepsOfAll [3, 7, 27]}"
```

<!-- output: run partial-map.sw -->
```text
steps: [7, 16, 111]
```

A caller whose type doesn't say `Partial` gets `E-PARTIAL`, which names the callback. `List.filter`, `List.find`, `List.any`, the folds and the other list functions whose callback type has an `{e}` take partial callbacks in the same way. A callback whose type has no `{e}`, such as `List.sortBy`'s comparison, must finish, and giving it a partial one is a type mismatch that says so.

`Partial` keeps the rest of the program honest: a function whose type doesn't say `Partial` is known to finish, which is what proofs about it rely on.

## Fuel, and when to use it

Fuel is an extra `Nat` argument that goes down at each call, so the recursion ends whatever else it does. It is the last resort, not the first: it adds an argument, an arm for running out, and often a proof that there was enough. Choose in this order (the reasoning and the survey behind it are in [fuel.md](../proposals/fuel.md)):

1. **A measure the values show: `decreasing`.** If what shrinks is in the code's own values, say so and the compiler checks it, with no extra argument and no arm for running out. Newton's square root is such a case: while the guess is too big, the next guess is smaller.

<!-- snippet: fuel.sw#newton -->
```stitchwort
-- Newton's method for the integer square root: while `guess * guess > n`,
-- the next guess is smaller, so the guess itself is the measure.
def isqrtFrom (n guess: Nat): Nat
    decreasing guess
:=
  let next := (guess + n / guess) / 2
  if next < guess then isqrtFrom n next else guess

def isqrt (n: Nat): Nat := if n ≤ 1 then n else isqrtFrom n n

test "newton" := isqrt 0 == 0 ∧ isqrt 99 == 9 ∧ isqrt 100 == 10 ∧ isqrt 1000000 == 1000
```

2. **A bound from the input that `decreasing` can't see: fuel computed from it, with a proof that it is enough** (or that running out means something). A walk over a finite set of states either finishes or repeats a state within as many steps as there are states, so that count is the fuel, and running out means "it loops". 2024 day 6's guard patrol does exactly this:

<!-- snippet: ../../../aoc/src/Aoc/Year2024/Day06/Day06.sw@Sightlines.loopsFrom,Lab.loopsWith -->
```stitchwort
def Sightlines.loopsFrom (sightlines: Sightlines) (guard: Guard) (seen: Set Guard): (budget: Nat) → Bool
  | Zero => True
  | Succ budget =>
    match sightlines.nextTurn guard with
      | None => False
      | Some next => next ∈ seen || sightlines.loopsFrom next (seen.insert next) budget

def Lab.loopsWith (lab: Lab) (sightlines: Sightlines): Bool :=
  sightlines.loopsFrom lab.startGuard (Set.singleton lab.startGuard) lab.stateCount
```

3. **A process that may not stop, where you want to prove things about it anyway: fuel that fails explicitly.** The result type says it gave up (`Option`, `Fail`, or an outcome of your own), so the caller can't mistake running out for an answer, and any theorem that depends on the cap says so. Never return a made-up value of the answer's own type. `firstWhere` in the streams section above is this rule too:

<!-- snippet: fuel.sw#machine -->
```stitchwort
-- A machine with no known reason to stop (Collatz). Running out of fuel is a
-- result the caller has to handle, not a made-up answer.
def collatzWithin (fuel n: Nat): Option Nat := match fuel with
  | Zero => None
  | Succ fuel => if n ≤ 1 then Some 0 else (collatzWithin fuel (if n % 2 == 0 then n / 2 else 3 * n + 1)).map (+ 1)

test "a machine with fuel" := collatzWithin 100 6 == Some 8 ∧ collatzWithin 5 6 == None
```

4. **`{Partial}`, only when it is needed:** a loop meant to go on indefinitely (a game loop, reading lines until the input ends), or one whose termination you can't prove. No fuel, no cap to justify, and everything that calls it says `Partial` too. `sumLines` from [chapter 8](08-abilities.md) reads until the input ends:

<!-- snippet: sum-lines.sw@sumLines -->
```stitchwort
def sumLines (total: Nat): {IO, Fail, Partial} Nat := match IO.readLine() with
  | None => total
  | Some line =>
    let number := line.toNatOrFail
    IO.print "total so far ${total + number}"
    sumLines (total + number)
```

5. **Never an arbitrary constant with a silent fallback.** A guessed cap (`1000` steps, then return what you have) hides a wrong answer. If you must guess, give up explicitly (rule 3), name the constant and say why it was chosen, and have the message name it ("no sync within 10000 steps"). The hint `arbitrary-fuel` notices this shape: a fuel that every call in the namespace gives as a number literal (or a constant) and whose `Zero` arm is an ordinary value. It stays quiet where running out fails, is `None` or performs an action (the last turn closes the socket), or a call computes the fuel, and `@[allow "arbitrary-fuel"] -- why` records a fuel that is proved enough.

More: [syntax.md, `decreasing`](../syntax.md#decreasing), [`Partial`](../syntax.md#partial), and the design notes [well-founded-recursion.md](../proposals/well-founded-recursion.md), [mutual-recursion.md](../proposals/mutual-recursion.md) and [partial.md](../proposals/partial.md).
