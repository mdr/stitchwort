# SW-7250: why handler removal's compiled copies were slow natively, and the fix

18 December 2026, Fable, a spike after two Opus lanes stopped at D4111's
bar (D4117). The question: with closures' direct entries on, the machine
ran Day 18 a fifth faster, native code nearly twice as slow. Why, is it
cheap to fix, and what does it say about the design?

## The short version

- **The cause is one cliff in the native backend, not the translation.**
  Native code keeps a body's registers in machine registers only while
  the body has at most 128 registers and 512 bytecode instructions. Past
  either, it keeps them in a block of memory it allocates, fills and
  releases on every call. Ordinary code doesn't cross that line (with
  entries off, Day 18's largest body has 92 registers and 139
  instructions). The
  pass's copies crossed it by a factor of ten: `level`'s copy had 1,575
  registers and 4,064 instructions. 60% of the run was making and
  releasing those blocks.
- **The fix is in the pass, and is small.** Two changes, both on the
  branch: continuations are called instead of pasted in after 8 binds
  deep (was 100), and a new last pass renumbers a large body's slots so
  that branches share them. No copy on Day 18 then crosses the line.
- **Result, expressions ×180, entries on: 256.2 G → 55.7 G.** Main is
  153.1 G, so that is 2.75 times faster than main, under the 103 G stop
  line, and near the 52 G predicted. The hand-written twin, run the same
  way, is 41.1 G. Scan ×200 goes from 170.2 G on main to 131.9 G (−22%).
- **Recommendation: continue.** The next lane switches entries on by
  default after the differential tests, replaces the depth rule with a
  size rule, and finishes scan (its hot loop still crosses the line, and
  13% of its run is still the effect runtime).
- **A trap in how we measured.** The earlier "296 G" was 256 G of running
  and 40 G of recompiling. Two builds sharing a project's cache folder
  throw each other's native code away on every run. Each binary needs its
  own `--cache-dir`.

## 1. The numbers

`stitchwort run --native`, instructions retired, on Speedwell at a load of
7 to 25. Inputs as before: Day 18 of 2020 repeated 180 times, Day 3 of
2024 repeated 200 times; start-up is the same program on three lines (or
200 characters), taken off. Four interleaved rounds, the first discarded,
medians of three; **each variant with its own cache folder** (§5). Every
run of every variant printed the same answers. All **[measured]**.

| | expressions, net | scan, net | start-up (expressions) |
|---|---:|---:|---:|
| main (`c4800c618b`) | 153.1 G | 170.2 G | 2.4 G |
| lane 2's build, entries on | 256.2 G | 153.2 G | 5.6 G |
| this branch, entries off (the default) | 147.3 G (−3.8%) | 164.7 G (−3.2%) | 2.6 G |
| **this branch, entries on** | **55.7 G (−63.6%)** | **131.9 G (−22.5%)** | 3.4 G |
| hand-written twin (SW-7241), same input | 41.1 G | | 2.5 G |

So on expressions the pass now gets 2.75 times against the twin's 3.73,
and what it generates costs 1.36 times the hand translation.

## 2. The cause, with the evidence

**What the backend does with a large body.** `crates/native/src/n1.rs`
("Large bodies", SW-2557): a body with more than `VARIABLE_REGISTERS`
(128) registers or more than `PART_INSTRS` (512) instructions gets a
*register file*: `sw_regs_new` allocates and erases an array of three
words per register on entry, every read and write of a register is a load
or store, the body is cut into separate functions of 512 instructions
joined by tail calls, and on the way out `sw_release_down` walks every
register to drop it and `sw_regs_free` frees the array. It was built for
generated code such as a 250-element list literal, where Cranelift's
compile time blew up, and the doc there says "real bodies have at most
about 40 registers [and] 170 [instructions]". For `level`'s copy that is
a 38 KB array made, cleared, walked and freed on each of about three
million calls **[estimated from the call count on 60 lines]**.

**Which bodies crossed the line.** A listing of every body's size (now
`STITCHWORT_NATIVE_SIZES=1`), Day 18:

| | bodies | bytecode instructions | largest body | on a register file |
|---|---:|---:|---|---:|
| entries off | 156 | 2,340 | 92 registers, 139 instructions | 0 |
| entries on, lane 2's build | 252 | 39,373 | 1,575 registers, 4,064 instructions | 14 |
| entries on, this branch | 250 | 8,763 | 104 registers, 366 instructions | 0 |

The 14 were exactly the hot copies: `level` (three versions),
`chainLeft`'s, `many`'s, `manyFrom`'s and `manyRound`'s lambdas, and
`between`'s and `operand`'s.

**Where the time went.** A `sample` profile of lane 2's build with
entries on (4,904 samples, cut by `dev/sample_cuts.py`): the effect
runtime 0%, generated code 18.8%, freeing 67.0%, allocating 7.8%. By
innermost frame: dropping a value 33%, `sw_regs_free` 15%,
`sw_release_down` 8%, `sw_regs_new` 3.5%: 60% in register-file upkeep,
which is the "60% in `level`" the lane saw through `--profile`. The
handlers were gone, as designed; the time had moved into the backend's
slow path. With continuations called from depth 8 (the spike build) the
profile reads generated code 42%, freeing 28%, allocating 11%, no
register-file helper in it at all: the shape of the hand-written twin's
(43%, 34%, 13% in SW-7241 §2).

**Why the machine didn't show it.** The machine allocates a register
vector for every frame of every body anyway, so a larger one cost it
little, and it was faster because the handlers were gone. Only native
code has two regimes.

**Why the copies were so large.** Two habits of the pass, each harmless
alone:

1. *It pasted every continuation in place.* `T(bind(c, k))` inlined `k`
   until 100 levels deep. A parser is a long line of binds, and where the
   first part branches (an `if`, a match on `Done` or `Raised`), the rest
   of the line is pasted into each branch. `level`'s copy came to 2,062
   lines of IR nested 150 deep, and the program to 17 times its bytecode.
2. *Every pasted piece took fresh slots.* The lowerer numbers slots by
   scope, so two branches share them; the pass numbered each inlined
   clause and continuation past the end of the frame. So 1,529 slots,
   of which at most 126 hold something needed at any one point.

## 3. What I tried

Expressions ×180, entries on, net, own cache folder per variant. "Parts"
means on a register file.

| Variant | net | start-up | largest copy |
|---|---:|---:|---|
| lane 2's build | 256.2 G | 5.6 G | 1,575 registers, 4,064 instructions, parts |
| slots shared by scope only | 101.3 G | 5.5 G | 394 registers, parts |
| slots shared by liveness only | 68.2 G | 5.3 G | 128 registers, 3,230 instructions, parts |
| liveness, and the 512 limit lifted (one function per body) | 49.0 G | 16.1 G | the same, in machine registers |
| continuations called from depth 0 | 91.7 G | 2.7 G | 60 registers, 162 instructions |
| continuations called from depth 8, no slot sharing | 64.2 G | 3.0 G | 8 copies still over 128 registers |
| **from depth 8, slots shared by scope (committed)** | **55.7 G** | 3.4 G | 104 registers, 366 instructions |
| from depth 12 / 16 (liveness sharing) | 53.3 / 52.7 G | 3.4 / 3.5 G | up to 659 instructions at 16 |
| from depth 24 (liveness sharing) | 61.0 G | 3.3 G | over 512 again |

What these say:

- **Slot sharing alone** takes the block from 38 KB to 3 KB and the run
  from 256 G to 68 G, but the copies still run on a register file because
  they are too long.
- **Lifting the 512 limit** gets the best running figure, 49 G, and shows
  what the limit is there for: the first compile took 72 G instructions
  and 850 MB, and every later start 16 G against 3.4 G, because Cranelift
  is handed 3,000-instruction functions. Not a way forward as it stands.
- **Calling continuations instead of pasting them** attacks the size
  itself. It also shares code: a continuation reached from six branches
  is compiled once. Depth 0 (a call for every bind) is too many calls;
  8 to 16 is the flat part of the curve; by 24 the copies are over 512
  again.
- **Liveness sharing** (a slot is reused as soon as its variable is dead,
  even if still in scope) packs about a third tighter than scope sharing
  but breaks a rule the IR checker enforces (a slot isn't bound again
  while its variable is in scope), so I measured it with the check moved
  and did not commit it. With continuations called from depth 8, scope
  sharing is enough.

## 4. What is on the branch

- `crates/rt/src/direct/handlers.rs`: `OUTLINE` is 8, not half the depth
  limit. The mechanism (call the continuation's own copy) was already
  there for the depth limit's sake; only the threshold moved.
- `crates/rt/src/slots.rs`, new, run last in `lower_roots`: a body with a
  frame of more than 100 slots is renumbered by scope. It keeps the
  checker's rule, so the program is validated after it as before, and
  bodies of ordinary size are untouched (no snapshot changes expected).
  Two unit tests.
- `crates/native/src/n1.rs`: `STITCHWORT_NATIVE_SIZES=1` lists each body's
  registers, instructions and whether it is on a register file. This is
  the check a lane should run on any pass that grows bodies.
- Entries are still off by default. Turning them on changes what every
  program with a state handler runs, and the lane's tests are seven
  programs; that wants the on/off differential over the examples and AoC
  first (the verifier's or Overmind's job, not a lane's).

Tests run: `handler_direct::` and `partial_direct::` in the native `it`
binary (14 passed; they run entries on and off against the pass off), and
`slots::tests::` (2 passed). Day 18 and Day 3 gave the same answers in
every variant on the full inputs.

## 5. A trap in the measuring method

The native code cache (`.stitchwort/cache/native-code`) belongs to one
build: "a file of another build is ignored and replaced"
(`crates/native/src/code_cache.rs`). Interleaving main's binary with a
lane's in one project folder, as SW-7241's method does, means every run
finds the other build's cache and compiles everything again. The
three-line start-up run that follows straight after finds its own
build's cache and compiles nothing, so taking it off doesn't remove the
compile. For ordinary programs that is about 2 G (main: 155.3 G that way,
153.1 G with its own cache). For the copies on a register file it was 40
G: lane 2's "296 G" is 256 G of running. That is the "earlier build
measured 260 G, unexplained": that run happened to follow one of the same
build. The same variant measured 67.8 G in one of my sessions and 59.3 G
in the next for this reason.

The fix to the method: `--cache-dir` per binary (or per variant), first
round discarded. `docs/reviews/SW-7241-mechanical-twins.md`'s ratios are
little affected (its programs are ordinary-sized, and it notes one such
outlier), but lane 1's "646 G" and other figures from tonight's lanes with
entries on include an unknown amount of compiling.

## 6. What it says about the design

**"A copy per handler of everything" is sound for native code; "paste
everything into the copy" is not.** The translation (state threaded,
`Done`/`Raised`, a second entry on closures) does what the hand-written
twin does and now costs 1.36 times as much. What went wrong was a size
policy the design note never set: §2.4 says a clause is "inlined when
small, else a call", §4 expected the code to grow "by less than a
quarter", and the pass as built inlined without limit and grew Day 18's
bytecode 17 times (3.7 times now). Three things follow.

1. **The pass needs a size rule, stated in the backend's terms.** A copy
   should stay under the backend's two limits with room to spare, by
   construction: count the body as it grows and switch to a call when it
   would pass a budget (say 300 instructions), for continuations and for
   clauses alike. Depth is a poor stand-in: scan's `findAllFuel` is 757
   instructions at depth 8 because it is wide. This is the next lane's
   first job, and it should report §4's figures (copies, bytecode before
   and after), which stage 2 was to do anyway.
2. **The cliff itself is worth softening, separately.** A body one
   instruction over 512 runs several times slower than one under. Any
   later pass that grows bodies (the specialiser, more inlining) can fall
   off it silently, and nothing reports it. Cheap steps: a line in
   `--profile` or a debug check when a hot body is on a register file;
   and on that path, release only the registers that can hold something
   instead of walking them all. The 49 G figure says a body in parts with
   its registers in machine registers would be the real fix; that is a
   backend project, not needed for handler removal once the pass keeps
   its copies small.
3. **Slots after inlining should be compact everywhere.** `slots.rs`
   repairs it after the fact for large bodies. The cleaner end state is
   that anything that inlines numbers by scope as the lowerer does, or
   that compaction runs on every body; I limited it to large bodies only
   to keep this spike's change away from ordinary programs' bytecode.

A source-level translation (rewriting `Std.Parse` in state-passing
style) is not needed: the gap to the hand twin is now 36%, and the profile
has the twin's shape.

## 7. Recommendation

Continue handler removal. In order:

1. **Stage 1, lane 3 (Opus, about an hour):** entries on by default,
   after the on/off differential tests over the examples and AoC pass
   with them on (run by the verifier or Overmind); the size rule of §6.1
   in place of `OUTLINE`; `findAllFuel` under the limit. Predict
   expressions at or under 52 G and scan under 110 G; measure with a cache
   folder per binary.
2. **Scan's coverage:** 12.8% of scan's samples are still the effect
   runtime (`sw_eff_step` 14%), so some of its hot path is still a
   residual fold (`attempt`, `findAll`, `onFound` are the candidates).
   This was stage 2's scope already.
3. **Backend, small (Sonnet):** report a hot body on a register file, as
   §6.2.
4. Fix the measuring method in `docs/performance/` wherever it says to
   interleave binaries: a cache folder each.

## 8. Limits

- One machine, three kept rounds; counts within 0.1% across rounds once
  the caches were separate. User times agree (expressions 11.5 s on main
  and 4.3 s with entries on; scan 12.4 s and 9.6 s), but the load varied.
- The depth sweep at 12, 16 and 24 was run with liveness sharing, the
  committed build uses scope sharing; at 8 the two agree (56.1 and 55.7
  G).
- I did not run the heavy differential tests, the examples or any other
  AoC day with entries on. The default path changes too (the threshold
  applies with entries off, and large bodies are renumbered), covered
  here only by the 14 tests and the two benchmarks' answers.
- Scan's remaining gap is diagnosed from one profile and the size
  listing, not fixed.
- The earlier lanes' entries-on figures were not re-measured, except lane
  2's final build.
