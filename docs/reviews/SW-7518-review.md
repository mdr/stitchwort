# SW-7518: lending copies, reviewed

Reviewed 23 Dec 2026 on `lane/SW-7518` at 9a2df52c20, against `main` at 450da9ecfe
(borrow-inference.md §13, `crates/rt/src/lend.rs`, `borrow.rs`).

**Verdict: mend finding 1, then merge.** Nothing found frees live memory, frees twice, leaks,
or changes a result, a step or a frame. But claim 4 of §13.3 ("nobody drops late", so peak
memory doesn't rise) is false, and a program can go from changing an array in place to
copying it at every step. A one-line change mended all three programs that showed it and kept
the gain.

## Findings

### 1. A value marked shared may have only one holder, and is lent (must fix)

`hands_over` refuses the copy for `Fresh` and `Own`, not for `Shared`. `Shared` means that
another reference was held when the register was filled, not that one is held at the call:

```
let state := p.state          -- Shared
let s := sizeOf p (n % 3)     -- p's last use: p is freed
match step (n % 2) state n    -- state has one holder, and goes to step[lend]
```

`main`'s `step` owns `state`, so it changes the array in it in place. `step[lend]` borrows it:
the array it takes out is counted, so has two holders, and `set` copies it. The value is then
dropped whole after the call. Each program has a cold caller that hands over.

| Program | main | branch |
|---|---:|---:|
| 20,000 turns over an array of 100,000 | 0.011 G cycles | 29 G (about 2,600 times) |
| a list of arrays converted cell by cell | 0.310 G, 507 MB | +143.8%, 1,008 MB |
| a list of numbers converted to another type | 0.157 G | +5.1% |

The turn is O(1) on `main` and O(size) here. `main` does the same if the cold caller is
taken out, since nothing then makes the parameter owned: the weakness is older, and this change
spreads it to programs that had escaped it.

Tried, not committed: `r & MOVE != 0 && owned(st)` in `hands_over`. The first two are back to
`main`'s instructions within 6% and to its memory, the third to +3.8% (dev builds), and the
lookup loop keeps its -37.4%. Not measured with it: the core ten. It also refuses a field of a value
that is still held, which gains by being lent; keeping those needs the register it was read from to be
live at the call. In 12 AoC days, 69 of 240 calls of a copy drop an operand just after,
so the cost of the plain mend should be measured.

Test: `borrow::a_field_whose_holder_is_gone_is_not_lent`, ignored because it fails (50 array
copies; 0 without lending copies, and 0 with the mend).

§13.3 claim 4 and point 3 of `lend.rs`'s soundness note need rewording either way. By reading only: `f x x`
with the first `x` lent and the second handed over also keeps `x` until `f` returns.

### 2. `f[lend]` reaches the user (small)

The array-copy note of an ordinary run, native or machine, says ``copied in `Main.step[lend]` ``, and so does
`--profile`'s array section. `[reuse]` does this on `main` already. `shared::source_name` drops
other marks; it could drop both.

### 3. The gain on the core ten is within what a rebuild moves (note)

The final build measures -0.23% instructions and -0.01% cycles on the core ten, not -0.33% and
-0.3%. `expressions` reads +0.3% and +1.2%, where the log has -0.6% and +0.1%. Its borrow flags are the same in both
builds; what differs is code of the runtime library, which contains `borrow.rs` and was compiled
differently. So 0.9% of instructions there says nothing about this change. The lookup loop, const-fold,
bridge and scan-mechanical gain in both builds.

### 4. The caps add up (note)

Lending copies may add 25% of the program after reuse copies have added their 25%.

## §13.3, claim by claim

1. *A function like any other*: holds. The copy is compiled, inferred, rewritten and checked alone.
2. *A caller follows the flags of the body it calls*: holds. Calls are renamed before flags are stored.
   Functions without parameters would be looked up under the wrong site, but lowering makes those constants.
3. *The inference ends, each call under its final choice*: holds. A caller's own flag that flips
   rescans it, so a call accepted while its operand was lent is judged again. A copy's
   flag that flips only makes fewer calls hand over.
4. *Nobody drops late*: false, finding 1. True of tail calls, where any owned value refuses.
5. *Cells reused*: holds.
6. *Handlers that resume twice*: holds in the programs run.

**"Unchanged" in bfe5ec01ae is exact.** A scan reads the body's flags, its refusals and its
callees' flags, and each change marks its readers. Checked by inferring twice, with and without
skipping, and comparing flags, reasons and refusals: equal for 64 small programs,
12 AoC days and the self-hosted formatter.

## Programs

- 210 generated with a new seed (751800) on the final code, through the author's sweep: all have a copy, all
  the same with and without copies, at about 16 step and 16 frame limits each, with no leak and
  the machine's allocation trace.
- 14 of mine, through the same sweep, all the same: handlers resuming never, once and twice; mutual
  recursion; one value lent to two parameters, and lent and handed over at once; arrays; loop
  records and a lending copy of the same function; `bump`'s reuse beside `find[lend]`; closures; failures caught
  by `Fail.toOption`; merges; stored subtrees; finding 1's shapes.
- `--optimize` (clang 21): 25 programs, the 14, the lookup loop and ten generated, print what the
  ordinary build does.
- Names: the depth note, `--profile` native and on the machine say `Main.find`, not the copy. Finding 2
  is the exception. The pc map, a developers' file, lists `Main.find` and `Main.find[lend]` as two bodies.

## Cycles

Final code built with `task build:base`, least of 5 in a quiet window at 07:06; `same` is the
baseline's executable built again.

| | cycles | instructions | `same`, cycles |
|---|---:|---:|---:|
| the lookup loop (p5b) | -14.5% | -37.4% | 0.0% |
| const-fold | -2.0% | -2.3% | 0.0% |
| disk | -1.1% | -0.1% | +0.4% |
| bridge | -1.0% | -1.6% | -0.1% |
| scan-mechanical | -1.0% | -0.6% | 0.0% |
| expressions | +1.2% | +0.3% | +0.2% |
| memory-game | +1.2% | 0.0% | +1.4% |
| dijkstra | +0.6% | 0.0% | +0.1% |
| 2021 day 15 | +0.4% | 0.0% | 0.0% |
| core ten | -0.01% | -0.23% | +0.16% |

Two earlier windows aren't used: a `dev` build was measured by mistake, and another
lane's test ran in it. Peak memory is within 1% but for finding 1.

## Faults planted

| Fault | Caught by |
|---|---|
| a function whose parameter became owned isn't scanned again | five `reuse::` tests |
| handing over is judged by the original's flags | four older tests |
| the calls of lambdas and the entry are looked up one body along | nothing; now `an_anonymous_function_that_hands_over_calls_the_original` (new) |
| a copy's frames aren't counted with its original's | nothing older; now `the_depth_note_counts_a_lending_copy_as_its_original` (new) |
| copies are kept though every call refuses them | nothing: only the program's size changes |
| a flip doesn't rescan the callers; a refusal doesn't rescan its body, or its lambda | nothing, and by reading nothing can: only the reason named in the dump may differ |

## Not checked

Compile cost; x86-64; the JavaScript backend beyond reading that no expression names a copy; bodies compiled in parts;
what `--count-bodies` reports; an uncaught failure in a copy, beyond the limits; whole AoC, the roguelike
or tools/fmt running; the mend of finding 1 on the core ten.

## Second look (23 Dec 2026, at b73edce4de)

**Verdict: not yet.** The three programs of finding 1 are mended, and still nothing is unsafe. But the
same fault is open the other way round, with the same cost.

### 5. The original doesn't own what only its lenders' calls made it own (must fix)

`Params::follow` makes the copy own what the original owns. Nothing makes the original own what
the copy owns. Here `put` has a copy that lends its tree; its array isn't taken apart, so it isn't among
the copy's `lends`:

```
def put (n: Nat): Tree → Array Nat → Array Nat
  | Leaf, cells => cells.set (n % 100) n
  | Node l k r, cells => if n % 2 == 0 then put n l cells else put (n + k) r cells

-- many: keeps its tree, makes its array        -> put[lend], which now owns the array
put n t (Array.replicate 100 n)

-- loop: hands its tree over; the array's other holder is gone   -> put
let cells := p.cells
let s := sizeOf p (n % 3)
let next := put n (build (n % 2)) cells
```

On `main` the first call makes `put` own its array for both. Here that mark goes to the copy alone. The second
call goes to the original, and a `Shared` value marks nothing, so the original borrows the array and
copies it on every turn. `STITCHWORT_BORROW_DUMP` gives `put ooo` on `main`, and `put ooB` with
`put[lend] oBo` here.

| 20,000 turns, an array of 100,000 | main | branch | array copies, main and branch |
|---|---:|---:|---:|
| `put` as above | 0.045 G instructions | 118 G | 0, 20,000 |
| through a second function that tail-calls `put` | 0.050 G | 118 G | 0, 20,000 |
| two functions calling each other | 0.051 G | 118 G | 0, 20,000 |
| the array also held by a closure that is gone by the call | 0.066 G | 118 G | 0, 20,000 |

(Main is ba10bf0d02, the branch 4a8eaa3047, the lane's builds.) The lane's own sweep refuses all four at 9 turns
("array copies 9 over 0"); its generators never hand the walked value over while lending elsewhere.

**Suggested mend, not tried.** Start `infer` from the flags found with no copies: every original owns
what it owns on `main`, and a copy owns the same but for its `lends`. Owning is always sound, so this
needs no new argument, and it replaces `follow` and its rescans. "The copy only borrows, beyond what `f`
does, what its caller goes on holding" is then true by construction, not by keeping two sets of
marks in step. `plan` already has those flags; `apply` would need them kept or inferred again.
Patching `follow` to go both ways should mend these four too, but it is the third patch of one rule.

### The new logic otherwise

- `hands_over`: right. Every last use of an owned value at a lent parameter refuses, at this operand or
  another, whatever its state. A value still held is lent, and dropped later by its holder.
- `follow`: right in its direction. Flags only move to owned, so it ends.
- No value is released twice or never: `rewrite` and `check` are as they were, and read the final flags.

### Is the rescan after `follow` needed? (fault P9, caught by nothing)

I found no program that shows it, and by reading it can't change a flag. When a copy comes to own
parameter `q`, `q` isn't in its `lends`, so the function neither takes `q` apart nor passes it whole
to one that does. A tail call in the copy that passes `q` on marks the same parameter as the same call in the
original does, directly or through `follow`; two sources meeting at a jump have marked both already. Its callers
only lose marks. If this were wrong, `check` would panic (a tail call lending an owned register), not
miscompile. Keep the rescan: it is cheap, and the argument is long. The mend above removes the question.

### Is it worth its cost?

Once finding 5 is mended, yes, narrowly. For: a loop of lookups beside one owner gains 13%, const-fold 2%, bridge
1%, and which callers a function has no longer decides what the others pay. Against: the core ten
move by what a rebuild moves, each cached build pays (+3.8% for the formatter), executables grow 2.3%,
and two versions running have made a constant-time step linear. So I would merge it only with a rule that
holds by construction. If that rule loses the lookup loop's gain, drop the change.

### Run, and not run

Run: finding 1's three programs (back at `main`'s level: +0.1%, +0.9% and +0.5% instructions, the same
memory), six new shapes, and through the lane's sweep my 14 programs of the first review: all the same, no leaks. The
four that fail agree with `main` in output, and native code with the machine at every limit tried; their least limits
weren't compared, since the sweep stops at the array copies. An array put in a record and also passed is copied on `main` too.

Not run: the suggested mend; cycles; `--optimize`; the lane's 420 programs; a fault part-way other than
step and frame limits; the caps, which I only read.

## Last look (23 Dec 2026, at 12d534ab66)

**Verdict: merge.** Finding 5 is mended, and the invariant in `infer_lending`'s doc comment holds by construction.

**The invariant, by reading.** `solve` sets every parameter that `alone` owns to owned before its first scan, in
the original, and in the copy unless it is one of the copy's `lends`. The only write to a flag after that is
`Params::mark`, which makes it owned. So no call can lose a mark it gives without copies.

- *A copy of a copy*: none is made. `plan` takes only functions that are not a copy of either kind, and
  the pass runs once.
- *A function that exists only because of a copy*: none. A copy's body calls what its original's does, and
  the only new callees are other copies.
- *Changes after `plan`*: `apply` doesn't use `plan`'s flags. It infers `alone` again on the program it is
  given, with the copies' bodies left out, so all it takes from `plan` is `lends`. A parameter
  there that its body must own (reused, or meeting an owned value) is made owned by the copy's own scan.
- *The freedom left*: a copy borrows at its `lends` only if the call doesn't move the register, at that operand or
  another, and isn't a tail call holding an owned value. Then the caller's register holds the value until after the call, on
  `main` too, so the callee was never its last holder. `Shared` no longer matters: moved, it refuses like any owned value. A
  value itself lent to the caller has its holder further up.

**Programs**, the lane's builds of `main` and of 12d534ab66, at 2,000 turns over arrays of 100,000 (60 in the fourth new one, and
6 turns over 9 in the fifth). r1, r2, r3 and c1 are at `main`'s cost with no array copies. Six new shapes go through the freedom
that is left; each prints the same, copies as many arrays as `main` (in brackets), and is within 1.4% of its instructions:
a value kept on one branch only (1,500); one read from a pack that lives on, and one from a pack that is gone (0); two
lent parameters, one kept and one held last, in turn (1,168); closures that hold and lend (3,000); handlers resuming never,
once and twice over a lent state (0); a copy that passes its loan to another copy and to an owner (2,333).
All ten at a smaller size, with two older ones, go through the lane's sweep: least step and frame limits and array copies are the same with
and without the copies, native code stops where the machine does at each limit tried, and nothing leaks. In two of the six
no lending copy is made (the second and the fourth), so four of them test it.

**The new tests catch the fault.** With the starting flags dropped (`solve` given `None`), all four
`an_original_owns_…` tests fail, and so do `a_copy_owns_what_its_original_owns_elsewhere` and
`a_value_handed_over_at_another_operand_isnt_lent`. They name the parameter ("Main.put borrows parameter 2, owned
without the copies").

Not checked: cycles, compile cost, `--optimize`, the lane's 240 programs, and larger projects.
