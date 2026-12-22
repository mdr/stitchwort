# Review: native code told what its types say (SW-7477)

22 December 2026, Fable. A paper review of
[known-kinds.md](../proposals/known-kinds.md) and the trial on `lane/SW-7477`.
Reading only: nothing was built, run or measured here. Line numbers are `main`'s,
or the trial's `crates/native/src/kinds.rs` and `crates/rt/src/decl_kinds.rs`.

## Answer

**Build A. Don't build B as designed. Measure a smaller B that trusts no
declared type, and build that if it gets most of the gain.**

B as designed makes memory safety rest on two things nothing checks in a
shipped program: that every indirect call passes values of the declared type,
and that every cell matched at type `T` was built at `T`. Today a mix-up of two
types with the same number of fields is harmless, because compiled code tests
every tag. Under B it is a use after free. The gain is 2.6 points of
instructions on average (4.2 with clang) before rule 1's tests, and before the
tests the holes below need. That is too little for a rule every later pass must
keep for good.

**The smaller part ("local kinds").** Use only what one body's own instructions
establish, which the validator can prove from the bytecode alone: after a
`Switch` arm the value is a cell of that constructor or a plain tag (the switch
just read the tag); what a `Ctor` builds is a cell; a literal and a number
primitive's result are what they are; a token is as `Unpack` left it. No
parameter, result or field kinds. A wrong kind then needs a wrong `Switch`,
which is already unsafe today, so no new trust and no duty on any pass. Nearly
every data parameter is matched at once, so this should keep most of "surely a
cell"; it loses fields that are plain tags (a tree's colour) and parameters
passed on unmatched. The trial didn't measure it. It can: declare everything
unknown and keep the match sites. Half a day.

## 1. Is the source of kinds sound?

Mostly, if the erased program is well typed. Checked and fine: proofs and types
(dropped by the erasure mask before kinds are assigned), type variables,
functions and `Comp` (unknown), quotients (head isn't a data type), casts along
open goals (the run stops, `lower.rs:880`, `:1512`), mutual recursion (nothing
crosses bodies), shared constants (`opt.rs:214` keys include the type).

Not fine:

- **Two copies of the storage rules.** `decl_kinds.rs:73-116` repeats what
  `lower.rs:1374-1470` decides (text, `Nat`, array, float, `Int`, number-shaped
  types, one-field records). One of them will drift. `Fin`'s form even changes
  with a mode (`erasure.rs:463-470`).
- **Type numbers were never load-bearing.** Passes build and rewrite `Ctor` and
  `match` with a `TypeId` (about a dozen places in `opt.rs` and `direct.rs`,
  and the `Bool`/decision rewrites at `opt.rs:1650`, `:1706`, `:2255`,
  `:2419`). A wrong one costs nothing today. Under B it gives wrong field kinds.
- **Primitive results.** The design doesn't say whether they get kinds. The
  trial's table (`kinds.rs:721-790`) is, by its own header, rough.

## 2. The passes

In order (`lower.rs:236-265`, `code.rs:427`): `optimize` (inlining, known
constructors, case of case, `Bool` rewrites, copies for known arguments, lifted
lambdas and constants, records taken apart first, bind laws, unrolling),
`direct` and `optimize_twins`, `share_closed_data`, `prune`, `sums`, `trmc`,
`dead_params`, `reuse`, `slots`, the bytecode compiler, `borrow`.

Missing from the design's table: `share_closed_data`, `optimize_twins`, the
`Bool`/decision rewrites, unrolling, `hoist.rs`, `fusion.rs`, the bytecode
compiler's own registers, and the program codec (kinds must be saved, with a
format bump).

Places that put `Erased` where a typed value was, as `dead_params` did:

| Where | What | Safe under the design? |
|---|---|---|
| `dead_params.rs:55-61` | unread parameters and captures | yes, once declared |
| `trmc.rs:429` | the hole | yes, but see hole 3 |
| `lower.rs:1290` | the dummy argument of a delayed branch | only if the callee's parameter stays unknown; not verified |
| `direct.rs:714` | an empty request's argument | yes if twins stay unknown |
| `opt.rs:4009` | dropped captures | yes: captures are unknown |
| `opt.rs:3428` | a lifted constant's body | yes if lifted constants stay unknown |

## 3. Do the checks turn a wrong kind into a clean stop?

For direct calls, returns and compiled constructors, yes: the tests are made
from the final bytecode, so even the `dead_params` fault becomes a stop. The
holes, worst first:

1. **Indirect calls aren't tested.** The trial tests only `Call`, `TailCall`,
   `Return`, `Ctor` and `Fill` (`kinds.rs:469-509`). A function used as a value
   keeps its declared parameter kinds (`kinds.rs:193-209` skips fixed ones), so
   arguments through `Apply`, `Pap`, a handler's resume or a native's callback
   reach it untested. The measured gains include this trust.
2. **Field kinds rest on the type number** at the build and at the match
   agreeing. Nothing checks that outside tests.
3. **Any constructor field may be `Erased`** (`kinds.rs:487`), not just a
   hole's. A pass that erased a field would pass the test, and its reader would
   take it for a cell.
4. **Constants in the pool and data constants** are never compared with field
   kinds (`kinds.rs:211-221` only looks for functions). The validator could, on
   every build.
5. **The side table by position** (`code.rs:305` in the trial) must be remapped
   by `borrow` and any later pass. The proposed validator check would accept an
   entry on the wrong `Field`.
6. **The machine's check runs only in tests**, on paths the tests take. The
   one known fault was found by a hand-written probe, not by thirteen
   benchmarks.

A rule 1 stop in a correct program is still a miscompile. It is clean, not safe.

## 4. Worth it?

A: yes. B: not on these figures. Rule 1 costs up to 3.4%, closing hole 1 costs
more, const-fold got slower in cycles, and the upkeep never ends. Local kinds
cost no trust, so any gain is worth having.

## 5. If B is built anyway

Corrections: unknown parameters (or a testing entry) for functions used as
values, then measure again; `Erased` allowed only in a marked hole; type and
constructor inside the instruction, not a side table, with field number checked
against the constructor; constants validated; one storage-kind function in
`erasure.rs` that lowering itself uses; an audit of every `TypeId` a pass
writes; kinds for primitive results stated; the codec.

Order: A; local kinds; carry declared kinds unused; validator; the machine's
check, with fuzzers that generate data types, closures and unread parameters;
then B.

Tests before switching on: each kind source made wrong on purpose (parameter,
result, field, match site, constant, runtime-built cell; directly, through a
closure, a partial application and a handler) must stop cleanly, never crash.
A probe for each row of §2's table. The design's own list.

## Not checked

`hoist.rs`, `fusion.rs`, `specialise.rs`, `borrow`'s rewrite in full, `n1.rs`'s
templates, moves between native code and the machine at a limit stop, foreign
values, whether the fuzzers make the programs that matter.
