# Review: lane/SW-6644 (f46eb94d2), tuple-pattern projections in the last-use analysis

**Verdict: merge with one fix** (or merge and file the fix straight away; see finding 1). No unsound verdicts found: in every probe where the lane says "in place", the machine made no copy.

## What I checked

The lane binary was built in a temporary clone, since removed. Each probe ran on main's binary and the lane's with `run --machine --profile`. I compared the W-ARRAY-COPY verdicts with the runtime's "array copies". The runtime decides by reference count on its own (consume.rs module doc: "The runtimes copy by reference count"), so the two can disagree. The bad direction is the lane saying "in place" where the runtime copies, because `f.time` and the counter would then charge 1 instead of size + 1.

Probes are in `/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/review-6644/p/` (copy in `../review-6644-probes/`), with `cmp.sh` to rerun them.

| probe | shape | main | lane | rt copies |
|---|---|---|---|---|
| p3 | `((a, b) x => (a.set x 1, b.set x 2))` | copy ×2 | in place | 0 |
| p5 | nested `((a, (n, b)) x => …)`, both changed | copy ×2 | in place | 0 |
| p9 | `let a := p.fst; let n := p.snd.size; a.set 0 n` | copy | in place | 0 |
| p12 | the whole pair read by a function before the change | copy | in place | 0 |
| p17 | the whole pair read in the set's own later argument | copy | in place | 0 |
| p2 | callee `let (a, b) := p; (a.set …) + b.getOr…`, caller `g (x, x)` | copy inside g | copy charged at the caller | 1 |
| p14 | tuple fold called with `(x, x)` | copy ×2 inside | copy at the caller | 1 |
| p18 | `(a.set 0 9, b)` called with `(x, x)` | copy inside | copy at the caller | 1 |
| p19 | `Box (a: Type)` record, both fields the same array | copy inside | copy at the caller | 1 |
| p4 | the same field projected twice | copy | copy | 1 |
| p6 | the record used whole after the set | copy | copy (LiveRecord) | 1 |
| p7 | the record captured by a lambda | copy | copy (Captured) | 1 |
| p8 | let pair `(x, x)` destructured | copy | copy | 1 |
| p10 | the other field projected after the set | copy | copy (LiveRecord) | 0 (overcharge, safe) |
| p1, p11 | callback returns `(c, c)` / `(d, d)` | copy (UnknownCallback) | same | 0 (overcharge, safe) |
| p15, p16 | the record captured in a later fold step's callback | copy | copy | 1 |
| p13, p20 | function field applied (`p.fst p.snd`), then changed | copy at the caller | same; `.time` refused (E-NO-TIME) on both | 1 |

Aliasing between fields is always caught at the caller. The callee's summary consumes `Param(i, [j])`, and the caller's `judge` of `(x, x)` sees the second `x` as a later use. Callback results like `(c, c)` fail the unshared-result check, so `foldLeft` hands nothing over.

I didn't measure native code's copy counts: `--profile` on native needs samply, which isn't on the PATH. Native compiles from rt's IR (`crates/native/src/{aot,n1}.rs` use `stitchwort_rt`), so I expect the same ownership behaviour, but I haven't verified it.

## Findings

1. **New E-NO-TIME for callers that pass a shared array inside a tuple** (fix before or straight after merging). The tuple callee now consumes field j. A caller that passes an array it uses again, inside a constructor, is charged the copy at the call. `time.rs::copy_cost` then asks `type_value` for the constructor value's type, gets nothing, and refuses. Reproducer (t3.sw in the probes folder):

   ```
   def tally (xs: List (Nat, Nat)) (start: (Array Nat, Nat)): (Array Nat, Nat) :=
     xs.foldLeft start ((acc, count) x => (acc.set x.fst x.snd, count + 1))
   def useTally (a: Array Nat): Nat := (tally [(0, 1)] (a, 0)).fst.size + a.size
   theorem t4: useTally.time hundred = 0 := byComputing
   ```

   main: `useTally.time hundred` computes to 114. Lane: `E-NO-TIME: useTally.time isn't generated: … inside a value whose type the time function can't name`. The same refusal already happens on main for a plain record built at the call (`h { one = x, two = y }` + `x.size`, `caller3` in t3.sw), so the cause is older. The lane spreads it to tuples, the very shape it targets. The fix belongs in `copy_cost`: when the target is a record constructor, step into its argument j by syntax before calling `type_value`; or take the field's type from the callee's parameter type. The new tests should be `.time` theorems for both t3 cases. Whether any existing AoC `.time` theorem hits this is unknown: the rolling check or the verifier would show it.

2. **Nit: `projection_of_var` doesn't check the number of arguments.** It treats `let a := p.fst p.snd` (a function field applied) as field j itself. The other site checks `k + 1 == def.arity()`; this one should require `args.len() == arity`. It isn't reachable as an undercharge today: a function field is never judged owned (a lambda or def gives NotOwned), and `.time` refuses over-applied projections anyway (p20, t4). Tighten it so a future change to `judge` doesn't make it reachable. `judge`'s own projection branch (consume.rs ~1871) has the same gap, from before this lane.

3. The `array-copy-none` hash snapshot also changes its `expression:` header (`"lines(session, d, f)"` → `lines`). It's harmless re-recording churn: main already has both forms (562 files with `lines`, 570 with `lines(session, d, f)`).

## Not done

I didn't run the lane's new tests: the probes reproduce the rt test (p3 shape) and the warning examples. I didn't run any AoC checks.
