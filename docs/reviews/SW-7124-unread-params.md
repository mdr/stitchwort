# SW-7124 review: unread parameters and unread record fields

Reviewer: Opus (paper lane), 16 Dec 2026. Branch `lane/SW-7124`, commit
481c5370e. Binaries: the lane's `target/release/stitchwort` (after) and
main's (before). Probes are in the session scratchpad, `r7124/`.

## Verdict

**Changes needed (one blocking undercharge).** The `unread_param` half
follows `dead_params` closely enough on every case I probed. The
`unread_fields` half assumes the optimiser always removes a field that
nothing projects, and it doesn't when a lambda captures the record. On
that program the charge drops from a copy to none, there's no warning, and
the machine still copies.

## Blocking

**B1. `unread_fields` treats a field read inside a lambda as a projection
the optimiser removes** (`crates/elab/src/consume.rs:1206`).

```
type Duo = { left: Array Nat, right: Array Nat }

def keepsLeft (l: Array Nat) (r: Array Nat): Nat :=
  let o: Duo := { left = l, right = r }
  ([1, 2, 3].map (u => o.left.size + u)).sum

def p4 (a: Array Nat): Nat := keepsLeft (a.push 1) a
```

`p4.time (Array.replicate 50 0)`: **76 before, 26 after**. W-ARRAY-COPY
warnings after: 0. `run --machine --profile`: **1 array copy, 50
elements**. The lambda captures `o` whole, so the runtime builds the record
with `r` in it. That makes `r` a read in `dead_params`, `a` is passed, and
the `push` copies. The analysis counts `o.left` inside the lambda as
"projected" (`subterms` crosses binders) and decides that `r`'s field is
dead.

Fix: count any use of `x` under a lambda (or anywhere the optimiser may
not resolve the known constructor) as a whole use. That means not crossing
`Lam` in the `unread_fields` walk, or making `projected` require binder
depth 0 relative to the `let`. Add `p4` as a `cost_audit` pair and a
machine case.

The same kind of gap probably exists wherever the optimiser gives up: a
body nested deeper than `MAX_NESTING` (1000, `crates/rt/src/opt.rs:103`)
is left as lowered, and `FUEL` (200) caps the rewrites. I didn't probe
these for lack of time. Either they make `unread_fields` an imitation that
needs a documented limit, or the elaborator should take the field-dead
fact from the same rule the runtime uses rather than copying it by pattern.

## Should fix

**S1. Unsaturated calls aren't excluded** (call site,
`consume.rs:1388`, and the `handed` pass-through in `unread_param`).
`dead_params` erases an argument only when `args.len() == unread.len()`. A
partial application or function value passes everything ("Otherwise calls
only"). The elaborator skips a variable for an unread parameter at any
arity. My probe `p1` (`[1, 2].map (ignores l)` after `l.push 1`) went
**67 → 17 with no machine copy**: the optimiser specialised the `map` and
removed the partial application, so the lower charge happened to be right.
It's correct only because of the optimiser, not by rule. Require
`args.len() == arity` in both places, or explain in a comment why the
optimiser always makes it so.

**S2. Natives and other run-time replacements.** `unread_param` now falls
back to `computing_body()` for every def. For a def the runtime runs as a
`GlobalKind::Native` (or through `fin_natives`), `dead_params` never
erases anything (`params` is empty for non-functions), even when the kernel
body ignores a parameter. Return `false` for natives
(`reading_native` / `consuming_native` / native table) before reading the
body. I didn't find a std native with an ignored array parameter in the
time, so this is latent.

**S3. Depth cap returns "read" only for the deepest frame.** `DEPTH = 8`
(`consume.rs:1152`) is fine as a cutoff because it answers `false`
(read). Say so in a comment, since the doc's "greatest such set" isn't
what the code computes past 8 levels.

## Cases checked against `dead_params` (machine is the referee)

| Case | Analysis | Runtime | Result |
|---|---|---|---|
| Parameter read only in a type or a proof | `Var` counted as a mention → read | erased, unread | overcharge only (safe) |
| Captured by a lambda (`unread_param`) | mention → read | capture may be erased | safe |
| Passed to an effect handler / operation | handler is a lambda (mention); operation has no body → read | — | safe |
| Lifted `match` helper | `own_run_body` as before | same | unchanged |
| Higher-order call, head a variable | mention → read | passed | safe |
| Partial application | skipped as unread | passes it | S1; `p1` saved by the optimiser |
| Mutual / self loop | `assumed` = greatest fixpoint, like `unread()` | same | matches |
| Field of a parameter record (`p3`) | skipped | no copy | `p3`: 56 → 6, machine 0 copies, correct |
| Record captured by a lambda (`p4`) | field dead | field kept | **B1** |
| Record matched / passed whole / nested in another record | use → field kept | kept | safe |

**JS target:** `.time` and W-ARRAY-COPY describe the machine and native
runtimes. Under `--js` arrays are version arrays and nothing is copied
(guide ch. 6, "In place"), so the JS backend not running `dead_params`
doesn't matter for the cost model. The module doc should say that the
charge models `stitchwort run`.

## Nits

- `consume.rs:1188`: the "each hand-over is also counted as a mention"
  arithmetic (`mentions > handed.len() + dead`) relies on every `handed`
  and `dead` entry also being visited as a bare `Var`. That's true today,
  but it would be clearer as one walk that classifies each occurrence.
- The new comment at the call site ("the runtime takes a record apart
  before it reads a field and the whole again") reads oddly. Say what
  makes `o.left` trivial by the time `dead_params` runs (known-constructor
  resolution or `take_apart`).
- `unread_fields` and `is_variable_or_field` both reimplement the
  saturated-projection test. One helper would do.

## Not done

I didn't run the probes past `MAX_NESTING` / `FUEL`, didn't search for a
std native with an ignored array parameter, and didn't run any test.
