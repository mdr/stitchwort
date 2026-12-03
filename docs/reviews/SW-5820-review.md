# SW-5820 review: `Ord.compare.cost`

Reviewed: `git diff main...lane/SW-5820` at e6fa48931, with the lane's release
binary (copied to `sw` in this folder). Probes are in `p1/` (single files),
`proj/` (five namespaces using `.cost`) and `proj2/` (the same shape with plain
`.time`, run on main's binary and the lane's).

## Verdict: merge after fixes

The meaning is sound: I could not make `M.cost` stand for anything other than
the term a caller's time function passes. Two things should change before
merge (F1, F2), and F2 is a decision about the lane's own flagged call, the
pre-pass.

## 1. Soundness and meaning

`M.cost` elaborates to `Ann(cost, type)`, where `cost` comes from the same
`Walk::method_cost` a derivation uses, and the kernel checks the declaration
afterwards. So a wrong `.cost` could only give a statement that fails to
connect to `f.time`; it can't prove a false bound about `f`. Checked cases:

| Case | Result |
|---|---|
| Derived record (`Spot`) | `Spot.%compare.time a b`; `= 0` refused with a counterexample (`b.sw`) |
| Queued, type known late: `(f => f 1 2) Ord.compare.cost` | resolves to `Nat.compare.time` / `Int.compare.time` (`e.sw`) |
| Queued under binders, `List Spot` | equals `List.compareLex.time Ord.compare xs ys Ord.compare.cost` by computing (`h1.sw`) |
| Parameter instance `[auto ord: Ord k]` | refused, E-NO-TIME |
| Explicit parameter `(inst: Ord Spot)` | refused (resolution picks the local one, as a call would) (`c.sw`, `d.sw`) |
| Parameter inside a known instance: `List k`, `Tagged k` | refused, E-NO-TIME (`a.sw`, `g2.sw`) |
| Instances with parameters: `Tagged Nat`, `List (Tagged (Nat, Option Int))`, `Set Nat`, `Mod n` | right terms, context variable `n` handled (`g2.sw`, `h2.sw`) |
| Hand-written, `Ord.fromCompare Hand.cmp …` | `= Hand.cmp.time a b`, and `useIt.time s h = Set.contains.time s h Ord.compare.cost + 1` by computing (`g6.sw`) |
| Hand-written, `Ord.byKey` | applied form works; unapplied form fails badly: F1 |
| Instance declared after the theorem in the file | works (`g1.sw`) |
| Lazy std type (`Path`) | works (`f8.sw`) |
| Other methods: `Add.add`, `DecEq.decide`, `Show.toText`, `Ord.lessThan` | 1, `Nat.decEq.time`, `Nat.toText.time`, 0 |
| Across namespaces | `Top` proves `has.time … = Set.contains.time … Ord.compare.cost + 1` from `Use`'s lemma and bounds from `Main`'s (`proj/`) |
| A different instance than the call's | not constructible: instances are keyed `(interface, type)`, and `.cost` resolves through the same `auto` obligation as a call |

The stand-in `Member` (`id: DefId(usize::MAX)`, no parameters, empty group) is
safe: I read every use of `self.m.*` and `self.group` in `Walk`; none indexes
by the id, and the `failing` flag only matters for the member's own row
parameters, of which there are none. So the term is also what an
`f.failTime` passes.

## 2. The pre-pass (`ensure_instance_times`)

It makes time functions for every instance of the interface loaded in the
session, and of every interface those fields reach. What that costs, measured:

- **How many.** One theorem naming `Ord.compare.cost` at `Spot`: the unit
  holds 160 declarations, about 150 of them time functions it doesn't use
  (9,813 nodes against about 340 for the equivalent `.time` unit; about 20 ms).
  In the hash-stability test session, where all of std is loaded, the
  example's snapshot has 394 `.time` lines of 478, including
  `Std.Omega.NTerm.%compare.time`, `Std.Doc.Proofs.Edge.%fields.time` and
  `Std.Args.Tests.Options.%compare.time`.
- **The set depends on the session, not the unit.** `proj/`: `Probe.Main`
  imports only `Probe.Types`. `Probe.Other` (not imported, an unrelated type
  with a derived `Ord`) loads first. Editing `Probe.Other` alone makes
  `Probe.Main` a cache miss (its entry held `Zed`'s helpers' time functions:
  168, then 169, then 170 declarations), and `Probe.Top`, which imports
  `Main`, is elaborated again too. Checked alone, `Main` holds 160. Nothing
  in the key covers this.
- **Hashes.** No other declaration's hash changes: the theorem's term refers
  only to what it uses. But the unit's list of definitions does, so
  `library__hash_stability__method-cost.snap` will change whenever any std
  comparison helper or anything it calls changes, or a std type gains an
  order. The verifier runs hash snapshots on every batch.
- **Replay.** Cold then warm is clean with one job and with two, checking
  `Main` first or `Use` first, and with `--recheck` (no refusals). Entries
  converge through the existing miss-and-rewrite.
- **Order.** `tables.instances` is a `HashMap`, so the order time functions
  are made in varies by run. Hashes are by content, so I found no effect; I
  did not check whether entry bytes differ.

## 3. Errors

- Parameter instance, no instance, unknown type, `Nat.add.cost`: clear and
  placed on the name.
- F1 below: an error placed in another declaration.
- `(Add.zero.cost: Nat)` (a method that isn't a function): E-CANNOT-INFER
  with the note "say the type: `(Add.zero.cost: T → T → Nat)`", which is the
  wrong shape, and there is no way to say the instance. Minor.
- Parameter inside a known instance (`List k`): "why: it calls `Ord.compare`
  on a dictionary that isn't its parameter or a known instance". "It" has no
  referent here; the plain-parameter wording would fit. Minor.

## Fixes before merge

**F1. Unapplied `.cost` at an `Ord.byKey` instance fails, in the wrong
place.** `p1/g5.sw`:

```
instance Hand.instOrd: Ord Hand := Ord.byKey ((h: Hand) => h.n) Hand.inj
theorem viaSet ∀ (s: Set Hand) (h: Hand): Set.contains.time s h Ord.compare.cost = 0 := byComputing
```

gives `[E-CANNOT-INFER] can't work out the type of this` pointing at
`(h: Hand) => h.n` in the instance, "1 error: in `viaSet`". So does
`def c: Hand → Hand → Nat := Ord.compare.cost` (`g4.sw`). Applied
(`Ord.compare.cost a b`) it works, which is the only shape the example's
`Item` case tests, while the docs say the hand-declared case works for
`Set.contains.time`. The root is older than the lane: on main,
`useIt.time` for a `Set Hand` lookup is E-NO-TIME, "the kernel refused it:
can't work out the type of this" (`g3.sw`, both binaries). Smallest fix
here: check the cost term where it is made and report E-NO-TIME on the
name, add this shape to the examples, and say in the docs what works. The
root cause is a ticket (below).

**F2. Narrow the pre-pass, or accept its costs knowingly.** As it stands a
`.cost` unit's cache entry depends on unrelated namespaces loaded before it,
and the new hash snapshot depends on most of std. An alternative that makes
exactly what the declaration needs: `Walk` already has `Discovery.missing`
for time functions reached through a known instance; let
`instance_method_cost` collect them, fail the declaration with a marker, and
have the module driver make them and check the declaration once more. If the
pre-pass is kept for now, the snapshot at least shouldn't list time functions
of definitions outside the unit.

## 4. Tests

The examples can't pass without the change (main's binary gives 10 errors on
`accept/method-cost.sw`). I could not run them by name: the example tests'
names don't contain the file name, and running the kind is the suite. I
checked `accept/method-cost.sw` with the lane's binary directly: it checks.

Missing:
- a project test of `.cost` across namespaces and the cache (`proj/` is one);
- unapplied `.cost` at a `byKey` instance (F1);
- a queued use under binders, and a parameterised instance with a context
  variable (`Mod n`);
- a method other than `Ord.compare` (`Show.toText.cost`, `Add.add.cost`) and
  a non-function method;
- a parameter inside a known instance (`List k`) as a reject example;
- a hand-written `fromCompare` instance tied to an `f.time` (`g6.sw`).

## Findings to file

1. **`f.time` is refused for a caller of a `byKey`-keyed set** (on main):
   the cost of a field built by `Ord.byKey` with a lambda key doesn't type
   check in the kernel. `p1/g3.sw`.
2. **A namespace that holds time functions is elaborated again on every run
   in which a dependent is checked** (on main, plain `.time`): `proj2/`,
   `Probe.Main` shows as elaborated, 9 declarations, on each run after an
   edit to `Probe.Top`, while `Probe.Use` (which depends on the time
   functions) replays. Same on the lane, where it is 160 declarations.
3. `ensure_instance_times` iterates a `HashMap`; sort by `DefId` if entry
   bytes should be reproducible.
4. The two minor error wordings in section 3.

## Not checked

- Whether a namespace's interface digest includes held time functions (the
  `Top` miss after `Main`'s is consistent with it, but could be the changed
  entry alone).
- An `f.failTime` caller compared with `.cost` by a theorem: my probe's
  statement was wrong for other reasons; the claim above is from reading
  the code.
- Local `instance` declarations inside a definition, if the language has
  them.
