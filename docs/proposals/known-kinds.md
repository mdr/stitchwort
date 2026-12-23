# Native code told what its types say (SW-7477)

> **Not to be built as designed** (22 December 2026). The review,
> [SW-7477-design-review.md](../reviews/SW-7477-design-review.md), found that its safety rests on
> things nothing checks in a shipped program. The part that needs no kinds is SW-7490; a smaller
> version, kinds known inside one body only, was measured in SW-7492 and isn't worth building (§9).

22 December 2026, Opus. A design for stage 2 of
[leaner-native-code.md](leaner-native-code.md), for review; nothing is built.
Figures are **[measured]** with a throwaway probe on thirteen programs (twelve
with clang), every output checked; the full table is in that stage's entry.

## 1. What it is and what it buys

Compiled code tests at run time what kind of value it holds. Two changes remove
most of those tests:

- **A, no types needed.** A two-way `Switch` is a compare and a branch. A reuse
  token the compiler made isn't tested for size and sharing again. A cell about
  to be refilled isn't emptied first.
- **B, declared kinds.** A value that can't hold a reference isn't counted, and
  one that surely does is counted without a test.

| Instructions saved | A, ordinary | A and B, ordinary | A, clang | A and B, clang |
|---|---:|---:|---:|---:|
| rbmap | 11.5% | 17.4% | 7.0% | 19.2% |
| const-fold | 4.6% | 8.2% | 4.1% | 9.9% |
| mean of all | 4.0% | 6.7% | 2.4% | 6.6% |

A goes first: it can be judged one body at a time. The rest of this note is B.

## 2. Where kinds come from

A **kind** is a set of value tags, with the data type if it has one. Lowering
works it out from the head of a declared type:

| Type | Kind |
|---|---|
| `Nat`, and types stored as numbers | small or big number: still tested |
| `Int`; `Text`; `Float`; `Array a` | small or big; text; float; array |
| a data type | plain tag, cell or both, by whether its constructors store fields |
| a record stored as its one field | that field's kind |
| a type variable, function, `Comp`, or anything else | unknown |

It is recorded for each constructor field, function parameter and result. Each
`match` also gives its value's type and, in an arm, its constructor. Within a
body, kinds flow forward from these. Nothing is inferred from other bodies. A
`List Nat`'s elements are unknown. On disk 249 of 382 parameters get a kind, on
rbmap 38 of 43.

## 3. How they are carried

`Global` gets `kinds` (parameters and result), `CtorInfo` one for each field,
and `Code` a list of `(instruction, type, constructor)`. A function a pass makes
has unknown kinds unless the pass says otherwise. A pass that changes a
function's parameters in place must change their kinds too, and §4 catches one
that doesn't. What each must do:

| Pass | Duty |
|---|---|
| `opt`, copies for known arguments | drop the known parameters' kinds; added ones are unknown |
| `opt`, lifted lambdas and constants; `direct` twins | unknown |
| `sums`, `trmc` | the added sum is a number; the added cell is a cell, its index a number; a twin that fills a hole returns nothing |
| `dead_params` | **an unread parameter may be `Erased`: add that to its kind** |
| `reuse` | the added token is empty or a cell of the copy's size |
| `borrow` | moves instructions, and turns one `Unpack` into several `Peek`s: carry each entry to them |
| `prune`, `slots` | carry each function's kinds with it |

`dead_params` is why this needs care. A parameter of a one-constructor type is
surely a cell, but a function that only passes it on is given `Erased`. The
probe **segfaulted** on that, after every benchmark had run correctly.

## 4. A wrong kind, and why it can't happen

If a cell is taken for a plain value, its count is never raised, and it is freed
while in use; or never lowered, and it leaks. If a plain value is taken for a
cell, its number is used as an address. Three rules keep kinds true:

1. **What isn't shown is tested.** A body puts values in declared places: an
   argument, a field, a result, a hole. Where it can't show that the value has
   the declared kind (a closure's result passed as a `Tree`), compiled code
   tests the tag there and stops the program if it is wrong. The bytecode has
   no types, so a validator that refused these would refuse good programs. rbmap has 3 such
   places, disk 137, dijkstra 273. The tests cost 0 to 1.1% of instructions,
   but 3.4% on memory-game and 3.3% on bridge (4.4% with clang).
2. **A place that can never be right is reported.** If the kinds a value has
   and should have share no tag, a pass has gone wrong (as with `dead_params`),
   or the code can't be reached. The compiler refuses it in tests, and keeps
   rule 1's test otherwise. Ten programs had none.
3. **A result made by a tail call** is claimed only if the callee's kind
   supports it, since nothing is left to test it.

What is still trusted: a value matched at type `T` was built at type `T`.
Compiled code relies on that today, when it reads a field by its number. A
field's kind makes the reliance wider, so §5 tests it.

**A kind holds from its `match` onwards, never before.** A pass that moves a
read above the match that justifies it would break this. The review should look
at `opt`'s "taking records apart first" for that. It should also look at a cast
along a proof that rests on an open goal, where the run is meant to stop first.

## 5. What checks it

- **The validator**, on every build: rule 3, and rule 2 in tests; each kind
  list has its function's length; each `(instruction, type, constructor)` is on
  an instruction that can have one and names a real constructor.
- **The machine**, in tests: before each instruction, every register it reads
  is within its claimed kind, and so is every field read, runtime-built or not.
  It must know which registers have been moved out of.
- **Native code**, under a test option: a trap where a count is skipped or made
  without its test and the tag disagrees. The probe has this. It caught
  the `dead_params` fault and a kind made wrong on purpose.

## 6. Cache key, runtime-built cells, clang

**The cache key needs no change.** The key is a hash of the function's Cranelift
IR (`code_cache.rs`), or of its C text (`clang.rs`), and a kind acts only by
changing those. (So whole-program kinds would be safe with this cache too. They
would only make an edit to one function recompile others.)

**Cells the runtime builds** (`Some`, pairs, list cells, characters, errors,
file results) are typed by `Shapes`, not by compiled code, so rule 1 doesn't see
their fields. Each constructor in `Shapes` gets a test that builds it through
its native operation and compares its fields with their declared kinds. An
unfilled hole is `Erased`, and is never read before it is filled.

**Clang** gets the same IR, so it needs nothing of its own. Bodies that keep
their registers in memory get no kinds, as in the probe.

## 7. Order, tests, and where to stop

1. **A** in `n1.rs`, no types. Stop if rbmap saves under 8% on the ordinary
   build. Tests: a two-way switch on each constructor; a token that is empty,
   and one passed to a copy; a stop at the step or frame limit between an
   `Unpack` and its refill, since the cell then still holds what it gave up.
   The probe didn't cover that last case.
2. **Carry kinds**, unused: lowering, the passes in §3, the validator. No code
   changes, so the hash snapshots must not move.
3. **The machine's check**, on in tests, before any code relies on a kind. Run
   the examples and the fuzzers with it.
4. **B** in `n1.rs` with rule 1's tests. Stop if rbmap gains under 4 points over
   A on the ordinary build and under 8 with clang.

Tests for steps 2 and 3: the unread parameter; a hole in each field position; a
one-field record of each kind; a type variable at `Nat` and at a cell; a
closure's result in each declared place; big numbers.

## 8. Not known

- Why const-fold through clang takes 3 to 5% more cycles for 10% fewer
  instructions.
- Rule 1's cost through clang, beyond four programs. The figures in §1 leave
  rule 1 out.
- What the machine's check costs the tests.

**For Matt:** A saves 4% of instructions on average (2.4% with clang) at little
risk. B adds 2.6 points (4.2 with clang), and 6 (12 with clang) on tree code,
less rule 1's tests, for a change that can break memory safety if we get it
wrong. Build A now, and B after a review of this note? [rec: yes to both; if B
is only wanted for the ordinary build, it is a closer call]

## 9. Kinds known inside one body (SW-7492, 23 December 2026)

Measured as the review asked, and **stopped**: what can be had without new trust
saves too little. A body used only what its own instructions show (a switch, a
constructor built there, a literal, a number primitive), with every parameter,
result, field and array element unknown. Instructions saved on top of SW-7490,
the least of two to four runs, every output right [measured, on
`lane/SW-7492-probe`]:

| | trust the switch | after a field is read | switch tests | declared kinds (§2) | clang: trust | clang: read | clang: tests | clang: declared |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| core ten | 1.9% | 1.3% | 0.9% | 2.5% | 1.6% | 1.0% | 0.5% | 2.4% |
| rbmap | 5.2% | 0.1% | 3.2% | 8.1% | 7.7% | -0.5% | 1.9% | 12.8% |
| const-fold | 2.3% | 2.2% | 2.2% | 3.8% | 2.8% | 2.8% | 2.8% | 5.8% |

The line was 2% on the core ten or 5% on rbmap, on the ordinary build.

- **Trust the switch**: in a switch's arm, the value is that constructor's cell
  or plain tag. This just passes on rbmap, but it isn't free of new trust, as
  the review took it to be. A switch on a value that isn't a constructor
  isn't undefined today: it reads the upper half of the first word, which for
  other values is padding, and takes some arm or traps, touching no memory.
  Given the number 5, a match on a tree that reads no field ran its `Node` arm
  and returned [measured]. Memory is at risk only once an arm reads a field.
  With the switch trusted, an arm that only copies or drops the value would
  count a reference that isn't there, or miss one that is.
- **After a field is read**: a value is a cell once an instruction has read a
  field of it, which needs one today too. No new trust.
- **Switch tests**: that, and a two-way switch compares the value's kind as well
  as its constructor, and traps on any other. No new trust, for one more
  instruction a switch.

Time in cycles isn't given: the runs shared the machine. Not tried: the test in
switches of three or more arms, which use a jump table.
