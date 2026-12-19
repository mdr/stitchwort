# SW-7304: native code and stale registers, a soundness audit

Fable paper lane, 19 Dec 2026. Code read at `5860d8c140` (the SW-7301 fix,
`e74a6000af` and `20df886f54`, included). Line numbers are
`crates/native/src/n1.rs` unless a file is named.

## Verdict

**Clean: no second bug of the SW-7301 kind found.** Every instruction's
native lowering leaves its registers as `maybe_full` counts them, apart from
one deliberate exception (a register that only ever holds loans), and that
exception is safe. The SW-7301 narrowing (`self.full.iter().any(|f|
f.has(reg))`) is complete.

Three things come out of the audit all the same:

1. **A small failing-first reproducer for SW-7301**, which the fix lane
   could not make. It crashes the last pre-fix binary and is right on the
   machine and on today's native code (finding 1).
2. **The safety argument rests on two analyses agreeing that nothing
   checks** (`borrow.rs`'s register states and `n1.rs`'s `maybe_full`).
   SW-7301 was exactly such a disagreement. A cheap compile-time
   cross-check would turn the next one into a panic (finding 2).
3. Four smaller items: a latent trap in register-file bodies, two doc
   comments that are now false, a machine/native difference in `Hole Fill`,
   and a compile-time nit (findings 3 to 6).

How sure: the lowering of every `Instr` in `Gen::instr` and its helpers
(`unpack`, `ctor_reuse`, `apply`, `tail_apply`, `bind`, `effect`, `prim`,
`prim_owned`, `text_fold`, `global`, the exits and `release`) was read
against the machine's and against both analyses' transfer functions, and
the runtime helpers they hand values to. Read less closely, because they
keep values in SSA values and not in registers `maybe_full` tracks:
`emit_apply_any`, `emit_text_fold` and `n1/runtime.rs`. Nothing was built;
probes ran on existing binaries only.

## The invariant

Native code keeps a body's registers in Cranelift variables (or a register
file for a large body). Three places read a register *in order to drop it*:

- `assign` (line 3566): the old value of a destination;
- `release` (3907): a return's, a tail call's or a tail effect's registers;
- `exit_now` (3701): an error exit hands the registers to `sw_unwind`.

All three take their registers from `full[pc]` (`may_hold`, `live`), so the
invariant that makes them safe is:

> **(I)** At every pc, a register in `full[pc]` holds either an owned value
> or words that own nothing (all zero, a number, a tag). A register outside
> `full[pc]` holds no owned value.

The second half prevents leaks; the first prevents a drop of something the
frame doesn't own. A *lent* register (borrowed parameter, `Peek`, `Lend`)
holds words that look owning but aren't, so (I) needs: **a register that
holds a loan is never in `full[pc]`, and a loan's words are gone from a
register before it can be in `full` again.**

`borrow.rs` gives the first part. Its `check` runs over every rewritten
body with states `Empty / Plain / Own / Fresh / Shared / Lent`, and `join`
(line 316) refuses `Lent` meeting anything but `Lent` of the same root or
`Empty`. `maybe_full`'s transfer (3091) fills exactly where `borrow`'s
state becomes `Plain/Own/Fresh/Shared` and empties exactly where it becomes
`Empty` or `Lent`, with two harmless over-approximations (`Move` and `Take`
from an empty source count the destination full; natively it holds zeros).
So a register `Lent` at a pc is in no path's `full` there.

The second part is where SW-7301 was. A loan ends (`Lent` to `Empty`) in
these ways only, which `check_one` enforces:

| How the loan ends | Native code | Words left? |
|---|---|---|
| `Forget` | erased if the register is in `full` at any pc (4517) | only in a register never in `full` |
| moved to a borrowed position of a `Call`/`TailCall` | `call_operands` erases it (3604) | no |
| `Own`, then moved to an owned position | `operand` erases it (3582) | no |
| `Peek { dst: src, src }` | loan replaced by a loan | still a loan |
| a `Call` writes its result over a loan it passed on moved | erased by the move, then stored | no |

`Take`, `Drop`, `Unpack`, `DropReuse`, `Field` and `Move` of a lent register
are rewritten away (to `Lend`/`Peek`/`Forget`) and refused by the check if
they remain; a write over a lent register is refused (`dst_free`).

### Is the narrowing complete?

Yes. The narrowing leaves a forgotten register's words only when the
register is in `full` at **no** pc. `full` is filled by every instruction
that writes an owned value (each `assign` site is a `fill` in `transfer`;
checked one by one below), and each such instruction has a reachable
successor, so "in `full` nowhere" means "no reachable instruction ever
writes an owned value to it, and it is not an owned parameter". Such a
register holds loans and zeros for the whole body. Nothing drops it:
`assign`, `Drop`, `release` and the exits all ask `full[pc]`. Nothing reads
it as a value except where `borrow`'s state is `Lent`.

The test is over all pcs, not `full[pc]` at the `Forget`, which is what
makes a register reused across loans and owned values safe: if slot 4 is a
loan in one arm and an owned text in another (the SW-7301 shape), or a loan
early and a reuse token later, every `Forget` of slot 4 erases.

Two readers don't go through `full`, and both are covered by the same fact:

- `CtorReuse`'s fast path (5585) loads the token register and reuses the
  cell in place if it is unique. A token register is filled by `Unpack` or
  `DropReuse`, so it is in `full` somewhere and every `Forget` of it
  erases. (Before the fix, a stale loan in a token register could have
  been reused in place, not only dropped: a second consequence of the same
  bug, not a separate one.)
- Under `trace_refcounts`, `Unpack` writes all registers out, lets
  `sw_unpack` assign the destinations (dropping what was there), and reads
  them back (5456). A destination of `Unpack` is in `full` after it, so it
  never holds a stale loan.

### Does any path rely on stale words being harmless?

Yes, six, all sound:

1. `Forget` of a register never in `full` (above).
2. `release` in a variables body drops without erasing (3916). After it the
   frame returns, tail-calls, or jumps to `top`, which stores every
   parameter and erases every other register (4140 to 4149); `bind` and
   `effect` in tail position go on with an empty live set.
3. `Drop` of a register not in `full[pc]` does nothing (4189).
4. `Unpack`'s unique path leaves the moved-out fields' words in a cell it
   frees without a walk (`later`, 5515); a cell that is walked has them
   erased first.
5. `erase` of memory writes only the tag byte (3457): words 1 and 2 of a
   spill slot or cell field stay, and `Value`'s tag decides.
6. Spill slots a helper borrowed keep copies; nothing drops a spill slot
   except through `sw_unwind`, which is handed only what `full` lists.

## Each instruction

"St" is `borrow.rs`'s state, "mf" is `maybe_full`'s transfer.

| Instruction | Machine | Native | mf | Verdict |
|---|---|---|---|---|
| `Move` | clone, assign | `clone_from`, `assign` | fill dst | ok; a lent src is rewritten to `Lend` |
| `Take` | take, assign | load, erase src, `assign` | empty src, fill dst | ok |
| `Drop` | assign `Erased` | if `may_hold`: load, erase, drop | empty | ok |
| `Const` | clone of pool | inline small value, or `clone_from` pool | fill | ok; `Plain` counts full and drops nothing |
| `Captured`, `Global`, `StaticClosure` | clone | clone or helper's result, `assign` | fill | ok; `Global`'s first-use path exits with `live(pc)` before any register changes |
| `Call` | step, frame, operands (lent ones uncounted) | `count_step`, `push_frame` with `live`, then `call_operands`, then `call_result` with `live` less the moved | empty moved, fill dst | ok; an owned register lent to the callee stays in the caller's `live` and is unwound once |
| `TailCall` | operands, step, release | `count_step` (exit fetches the owned operands), `call_operands`, `drop_env`, `release(live less moved)` | none after | ok; a lent register is not in `live`, so not released |
| `Apply` | take f, step, frame, operands | `operand(f)` held as `extra`, exits drop it, args taken after the checks | empty f and moved, fill | ok |
| `TailApply` | as `TailCall` | `tail_apply`: both paths take args, then release what is left | none after | ok |
| `Prim` (not consuming) | reads registers in place | spill copies by pointer; no `MOVE` (lowering passes `moves = false`, `code.rs` 982) | fill dst | ok |
| `Prim` (consuming) | `get!` each | `operands` (move or clone), helper takes them | empty moved, fill | ok |
| `Prim Text.fold` | clones | `clone_from` each (masking `MOVE`, which is never set) | fill | ok |
| `Prim`/`TailPrim` effect, `bind` | `get!`, tail: pop and release first | `operand`s, tail: `release(live less moved)` before the helper | empty moved, fill | ok |
| `Pap`, `Closure`, `Ctor` | `get!` each | `operands`, then `assign` | empty moved, fill | ok |
| `CtorReuse` | take token | token erased on all three paths (5595, 5611, 5635) | empty moved and token, fill | ok |
| `Unpack` | take src; move or clone fields; token | erase src first, then both paths `assign` each field; token `assign`ed | empty src, fill fields and token | ok, including a field written to `src`'s register (the old value is the zeros just stored) |
| `DropReuse` | take src, assign token | erase src, helper, `assign` token | empty src, fill token | ok |
| `Field` | clone field | `clone_from` field | fill | ok; a lent src is `Peek` |
| `NatPred`, `IntOfNat`, `IntNegSucc`, `TextChars` | read src, assign | read (spill copy), `assign` | fill | ok |
| `Switch`, `NatCase`, `IntCase`, `NumSwitch`, `JumpIfFalse`, `Test`, `Jump` | read | read (spill copies for big numbers) | none | ok; `successors` (2980) lists every edge the code emits |
| `Return` | take src, release | load src, `release(live less src)`, `drop_env` | none after | ok; a lent src is `Own`ed first |
| `Unreachable` | error | `exit_now(live)` | none after | ok |
| `Peek`, `Lend` | uncounted clone, assign | plain load, `assign` (drops an owned old value) | empty dst | ok; dst is a loan, outside `full` after |
| `Forget` | take, check still owned | erase if ever in `full` | empty | ok (above) |
| `Own` | check still owned | increment in place | fill | ok |

Also checked:

- **Entry and `top`.** Owned parameters start in `full`, borrowed ones
  don't (3047). Non-parameter registers are erased at `top`; a self tail
  call releases, then jumps there.
- **Error exits.** Each exit is given `full[pc]` less what the instruction
  has moved out by then. Loans are never in it. A tail call's fetched
  operands are taken by `operand` (owned: an `Own` precedes a lent one).
- **Register-file bodies and parts.** A file body has no borrowed
  parameter (`keeps_register_file`, 2850), and `rewrite` emits `Peek`,
  `Lend`, `Forget` and `Own` only in a body that has one, so a file never
  holds a loan. There every register is owned or `Erased`: each move out
  erases its file slot, `Return` erases `src` before `sw_release_down`,
  and an exit hands over the whole file. Parts pass only the file, so no
  value is held across a part boundary. `STITCHWORT_NATIVE_PARTS=3` on the
  reproducer below runs correctly (lending bodies stay in variables).
- **Closures, paps, function values, adapters.** A function with a
  borrowed parameter is never a function value: `borrow::apply` owns every
  parameter of a function named by `Global` or `Pap` (and its reuse
  copies), and those two instructions are the only makers of `Fun::Global`
  (`machine.rs` 464; `native_abi.rs` 1399, 2225). The three users of
  `Context::functions` (`native_abi.rs` 2333, 2475, 2712) all start from
  such a value, so the `value{g}` adapter of a lending function, which
  would pass owned arguments to borrowed parameters, is never reached.
- **Direct twins and handled twins** (`direct.rs`) are ordinary globals
  entered by `Call`/`TailCall`. Roots (`compile_roots`) are constants.
- **Effect and handler entry.** The effect runtime's loop and leaves call
  closures and function values in the value convention, with owned
  arguments.
- **The code cache** is keyed by a function's Cranelift IR, so a caller
  compiled against a callee's old borrowed flags is not reused when they
  change (the increment is in the IR).

## Findings

### 1. SW-7301 has no small failing-first test; here is one (test gap, medium)

The fix's ticket records that a small native test did not reproduce. This
program does. One arm of an `if` leaves an owned text in slot 4 (read by a
non-consuming native, so never moved out); the other arm peeks `o.inner`
into slot 4, takes its fields and forgets it; after the join a tail call
releases slot 4.

```
namespace Probe

import Std (Text)

type Inner = | MkInner (name: Text) (n: Nat)
type Outer = | MkOuter (inner: Inner) (k: Nat)

def mk: Nat -> Text -> Text
  | 0, t => t
  | Succ n, t => mk n "${t}ab${n}"

def finish: Nat -> Nat -> Nat
  | 0, acc => acc
  | Succ n, acc => finish n (acc + 1)

def even: Nat -> Bool
  | 0 => True
  | Succ 0 => False
  | Succ (Succ n) => even n

def probeE: Nat -> Outer -> Bool -> Nat -> Nat
  | Succ fuel, o, flag, k => probeE fuel o flag k
  | 0, o, flag, k =>
    finish
      (if flag then
        let t := mk k "x"
        Text.length t
      else
        o.inner.n + Text.length o.inner.name)
      k

def loop: Nat -> Outer -> Nat -> Nat
  | 0, o, acc => acc
  | Succ n, o, acc => loop n o (acc + probeE 2 o (even n) n)

def main(): {IO} () :=
  let o := MkOuter (MkInner "hello${3 + 4}" 2) 9
  let r := loop 50 o 0
  IO.print "r = ${r}"
  IO.print "name = ${o.inner.name} ${o.inner.n}"
  let s := loop 50 o 0
  IO.print "s = ${s}"
```

The bytecode of `probeE` (`STITCHWORT_BORROW_DUMP=Probe.probeE`), the same
from both binaries:

```
   9: Call { dst: 4, .. } -> Probe.mk          arm A: slot 4 owned, left held
  10: Prim { dst: 8, op: Text(TextLength) } [4]
  11: Jump { target: 22 }
  13: Peek { dst: 4, src: 1, i: 0 }            arm B: slot 4 = o.inner, lent
  15: Peek { dst: 5, src: 4, i: 0 }
  16: Peek { dst: 6, src: 4, i: 1 }
  17: Forget { reg: 4 }                        the loan ends; words stayed
  22: Forget { reg: 5 }                        join: full has slot 4
  25: TailCall -> Probe.finish                 releases slot 4
```

| Run | Result |
|---|---|
| machine, either binary | `r = 3630`, `name = hello7 2`, `s = 3630` |
| native, main's binary (built 19 Dec 08:31, with the fix) | the same |
| native, binary of 17 Dec (`edd88dcf38`, before the fix) | no output, exit 139 |

A variant that also takes an error exit below the lending frame (the lent
arm adds `Text.length (deepT k)`, `deepT` a non-tail recursion; the loop
runs twenty times with `k = 5`, then again with `k = 50000000`) prints
`a = 400`,
the name, then `E-RESOURCE` (depth) on the machine and on today's native
code, and on the pre-fix binary panics at `crates/rt/src/text.rs:240`
("range end index 6 out of range for slice of length 1", exit 134): the
text's cell had been freed and reused.

The shape needs three things, which is why the lane's attempt missed: the
function must not be inlined into its caller (hence the `fuel` clause that
makes it recursive; without it the `if` moves into `loop`, where `o` is
owned); the `if` must be an operand, not a `let` (a `let m := if ...` gives
both arms `m`'s slot as scratch, and the result overwrites the forgotten
loan); and the flag must not be a constant at the call (or the arm is
specialised away).

The pre-fix binary was the one already built in the stale `SW-1223`
worktree, run with `--cache-dir` in this lane's scratch folder. That is
outside the brief's letter (main's binary only); it built nothing and wrote
nothing outside the scratch folder.

**Recommend:** add the program to `crates/native/tests/it/n1.rs` (output
and allocation trace against the machine), with a comment naming the three
conditions. Show it failing with line 4518's `if` body removed. Sonnet or
DeepSeek; 15 minutes.

### 2. Nothing checks that the two analyses agree (hardening, medium)

(I) holds because `borrow::transfer` and `n1::transfer` agree, register by
register, on what each instruction leaves. They are written separately, in
two crates, and a new instruction or a changed lowering has to be put
right in both and in `Gen::instr`. SW-7301 sat in that gap, latent on
`main`, behind a check (`borrow::check`) that passed.

**Recommend** a cross-check when a lending body is compiled (it is cheap:
`lent_table` is one forward pass, and a body that lends has at most
`borrow::MAX_INSTRS`, 512, instructions before the rewrite):

- for every reachable pc, no register of `borrow::lent_table(code)[pc]` is
  in `full[pc]`: an internal error naming the body, pc and register;
- at each `Forget` that is not erased, the register is in `full` nowhere
  (true by construction today; it pins the narrowing's premise).

And, for the fuzzers, a debug option that stores a poison value (an owning
tag with an unmapped address) where words are left stale on purpose, at an
unerased `Forget`, after a variables-mode `release` and at a moved-out
operand, so a wrong drop faults at the faulty instruction, not later in
the allocator. Optional; the cross-check is the part worth doing now.

Sonnet, reviewed by Opus (it is native code generation); 30 to 45 minutes.

### 3. Register-file bodies would drop every loan, guarded only by a size rule (latent, low)

In a file body `full` is empty, so the `Forget` guard is always false, and
`sw_release_down` and the shared exits drop every register. That is right
only because no file body holds a loan, which follows from
`keeps_register_file`'s `!lends` and from `rewrite` emitting the four lent
instructions only in a lending body. Neither is asserted where it matters.
Not reachable today.

**Recommend:** in `Gen::instr`, the `Peek`, `Lend`, `Forget` and `Own` arms
panic with an internal error if `self.in_file`. Fold into finding 2's lane.

### 4. Two doc comments are false since lending (docs, low)

- `maybe_full`'s doc (3037): "Every other register is `Erased` then". A
  lent register is not in the set and is not `Erased`.
- The module doc's "Registers" paragraph (68 to 76) says an empty
  register's words are all 0. Lines 11 to 15 say a lent register is a
  plain copy of words, but nowhere is it said that `Forget` erases only a
  register that is ever in `full`, or why that is enough.

**Recommend:** state (I) and the narrowing's argument (the paragraph "Is
the narrowing complete?" above, in three sentences) at `maybe_full` and at
the `Forget` arm. Fold into finding 2's lane.

### 5. `Hole Fill` writes its destination natively and not on the machine (divergence, low)

The machine's `Prim Hole(Fill)` arm (`machine.rs` 1384) fills the hole and
leaves `dst` alone. Native code assigns `Erased` to `dst` (`hole`, 5306,
and the generic path), dropping what was there. If the `filled` slot is
reused from a dead local that still holds an owned value, the machine
keeps that value until the slot is next written or the frame ends, and
native code drops it at the fill; with the fill in tail position
(`code.rs` 996, `Prim` then `Return dst`) the machine returns the stale
value where native code returns `Erased`. Both are sound; the difference
is drop timing, so at most an allocation-trace mismatch, and the result of
a fill is ignored. Whether a program reaches it was not established.

**Recommend:** the machine's arm assigns `Value::Erased` to `dst`, as
`prims::hole` returns. DeepSeek; a one-line change and a look at the
traces of the TRMC tests.

### 6. The narrowing scans every pc's set at every `Forget` (compile time, nit)

`self.full.iter().any(|f| f.has(reg))` is instructions times one word test
for each `Forget`. Bodies that lend are small, so it is not measurable
today. The set of registers ever in `full` can be made once beside
`maybe_full`, which also gives finding 2's second assertion a name to use.
Fold into finding 2's lane.

## Probes run

All under `nice -n 15`, each under a minute except two that hit their
60 s `timeout` (an exponential helper of mine, not a finding). Sources are
in the lane's scratch folder, `SW-7304/p1` to `p9`; `p6` is finding 1's
program and `p9` its error-exit variant.

- `p1` to `p5`: shapes where a lent arm and an owned arm meet. They showed
  what the lowering does with each (the lent side is moved to a call and
  erased, or the result overwrites it, or the inference owns the parameter
  with reason `Merge`), and that inlining removes the shape.
- `p6`, `p9`: above; also `p6` under `STITCHWORT_NATIVE_PARTS=3`.
- `p7`, `p8`: attempts at an error exit with loans live that the optimiser
  or the inference turned into non-lending code; no result either way.
