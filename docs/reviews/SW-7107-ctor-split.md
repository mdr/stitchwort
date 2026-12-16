# SW-7107 review: a `let`-bound literal or constructor splits by field

This is an Opus review of `lane/SW-7107` (9b5a1955c, board commit
a8eebf832), done on 16 Dec 2026. It is a paper review: no builds or tests.
I ran the lane's saved before and after binaries
(`scratchpad/SW-7107/before`, `after`) on small probes.

The change: `split_result` (`crates/elab/src/consume.rs:2432`) used to
split only a direct call with a `Res::From` summary (SW-7095). Now it hands
a `Term::Ctor` to the new `split_ctor` (`consume.rs:2474`). That function
judges `judge(v, [step], end(v))` once for each field that isn't erased,
with `Step::Field(k)` for a record and `Step::Ctor(c, k)` otherwise, and
gives `Own::Split`. It is only called after the judgement of the whole
value has failed. `Array`'s own constructor is excluded.

## Method

The probes are in `scratchpad/r7107/`. Each one is `hdr.sw` (the types
`Duo`, `Outer = { a: Duo, c }`, `Two`, `Either2 = A | B`, an indexed
`Vec2: Nat -> Type`, and `Proved` with an erased proof field) followed by
the probe's `NAME.b`. `run.sh NAME…` builds `NAME.sw` from those and, on
both binaries, prints:

- `check`'s warnings;
- `tm` (`go.time 50`, where `go n = grow (replicate n 0) (replicate n 0)`);
- the copies from `run --machine --profile`.

The base cost is 108–110, and each 50-element copy the time function
charges adds 50.

## Verdict

**Merge after the doc fixes (S1, S2).** I found no undercharge. I ran 51
probes, and in every one where the machine makes a copy, the after binary
charges it in `.time` exactly as the before binary does. Every time that
went down is in a probe where the machine makes no copy. The analysis
still over-charges in some places, which loses precision but is never
unsound. Those places are the precision items below, and none of them is
new.

### Why it is sound

The argument for SW-7095 carries over, and it is simpler here, because
the "callee" is the literal itself:

- **Each entry is the existing judgement with a path.** `judge`'s `Ctor`
  arm with `[step]` judges `args[j]` with an empty path. The whole-value
  judgement makes that same call for each field. So an entry is never
  more lenient than what the whole judgement checked for that field, and
  it uses the `let`'s cut, which is earlier than the use.
- **One array in two fields fails both entries.** The other field's
  occurrence of `l` is an earlier plain use before the cut, so `last_use`
  gives `UsedLater` (probes `sameUse`, `twoSame`). A field built from
  another field's source fails in the same way (`identL`, `identR`, and
  `nestAlias` through a nested literal). A field that only reads the
  source (`{ left = l, right = replicate l.size 0 }`, `readR`) holds
  nothing of it, so the `Kind::Read` exemption is right.
- **A whole use needs every entry** (`owned` → `split_roots(parts,
  None)`). So passing `o` whole, capturing it or returning it is judged
  as before (`whole`, `capt`, `retR`, `passR`).
- **A path into a constructor `o` wasn't built with** finds no entry and
  gives `Ok([])`. That is the `Ctor(c2, _)` rule `judge` already has for
  a literal written in place: the arm can't run.
- **Erased fields get no entry.** A path can't name one, since erased
  fields are proofs or types and hold no array. The indices that
  `split_ctor` uses (`k` over `args`) are the ones `judge`'s `Ctor` arm
  uses, so a tuple's type parameters line up (`tupF`, `tupS`).
- **Indices.** `split_ctor` doesn't refuse a constructor of an indexed
  type, but it doesn't need to. The places that consume a `Ctor` step
  already refuse paths the time function can't split. `Own::Field` sets
  `named = false` for a type with indices, so the root becomes a `Part`,
  and the summary builder at `consume.rs:1797` checks
  `copy_path_splits`. In `vecPart` and `sumParam` the warning's reason
  changes to "doesn't own it", and `.time` and the machine are unchanged.

## Probes

The columns are: the warning before → after, `.time` before → after, and
the machine's copies, which are the same on both binaries.

| Probe | Shape | Warning | `.time` | Machine |
|---|---|---|---|---|
| `base` | `let o := { left = l, right = r }; o.left.push`, `r` later | copy → none | 159 → 109 | 0 |
| `sameL` | `{ left = l, right = l }`, push `.left`, `r` later | copy → copy | 159 → 159 | 0 (precision; the runtime unpacks `o`) |
| `sameR` | the same, pushing `.right` | copy → copy | 159 → 159 | 0 (as above) |
| `sameUse` | `{ left = l, right = l }`, push `.left`, then `o.right.size` | copy → copy | 160 → 160 | 1 |
| `identR` / `identL` | `{ left = l, right = ident l }` and its mirror, both fields used | copy → copy | 161 → 161 | 1 |
| `pushR` / `pushL` | `{ left = l, right = l.push 2 }` and its mirror | copy → copy | 163 → 163 | 1 |
| `readR` | `{ left = l, right = replicate l.size 0 }` | none → none | 164 → 164 | 0 |
| `usesL` | push `.left`, `l` later | copy → copy | 159 → 159 | 1 |
| `usesLbetween` | `let s := l.size` after the `let`, then push `.left` | copy → copy | 161 → 161 | 0 (precision P2) |
| `whole` | push `.left`, then `duoSize o` | copy → copy | 164 → 164 | 1 |
| `wholeBefore` | `duoSize o`, then push `.left`, `r` later | copy → none | 166 → 116 | 0 |
| `again` | push `.left`, then `o.left.size` | copy → copy (now LiveRecord) | 162 → 162 | 1 |
| `nestAL` | `{ a = { left = l, right = r }, c = … }`, push `o.a.left`, `r` later | copy → copy | 164 → 164 | 0 (precision P1) |
| `nestALl` | the same with `l` later | copy → copy | 164 → 164 | 1 |
| `nestC` / `nestCr` | push `o.c` (holding `r`), `l` / `r` later | copy → none / copy | 163 → 113 / 163 | 0 / 1 |
| `nestAlias` / `nestAlias2` | `{ a = { left = l, … }, c = l }`, push one, read the other | copy → copy | 161 → 161 | 1 |
| `erasedA` / `erasedO` | `Proved` with `ok = byComputing`, push `arr` / `other`, `r` later | copy → none / copy | 159 → 109 / 159 | 0 / 1 |
| `sumA` / `sumAl` | `let o := A l; match o` (both arms push), `r` / `l` later | none / copy, unchanged | 108 / 159 | 0 / 1 |
| `sumB` | `let o := B l`, the `A` arm reads `l` | copy → copy | 159 → 159 | 0 (precision: the dead arm's `l`) |
| `twoL` / `twoR` / `twoSame` | `MkTwo l r` (`MkTwo l l`) matched | copy → none / copy / copy | 159 → 108 / 159 / 159 | 0 / 1 / 1 |
| `dual` / `dualB` | `type Dual = P2 a b \| Q2 c`, `let o := P2 l r`, push `a` / `b` | copy → none / copy | 159 → 108 / 159 | 0 / 1 |
| `dualPass` / `dualPassL` | `bumpA o` (changes `P2`'s `a`), `r` / `l` later | copy → none / copy | 160 → 109 / 160 | 0 / 1 |
| `vecL` / `vecR` / `vecLl` | indexed `VCons l (VCons r VNil)` matched | none (unchanged) | 158 | 0 / 1 / 1 |
| `vecPart` / `vecPartShared` | a field matched out of a `Vec2` parameter, put in `MkTwo` | copy (reason now "doesn't own it") | 164 / 166 | 0 / 1 |
| `twoParam` / `twoParamF` | the same with a `Two` parameter, `l` later / not | copy → copy at the call / none | 166 / 164 → 113 | 1 / 0 |
| `sumParam` | `MkTwo (match t with …) r`, `l` later in the caller | copy | 162 → 162 | 1 |
| `tupF` / `tupS` / `tupSl` | `let o := (l, r)`, push `.fst` / `.snd`, `r` / `r` / `l` later | none / copy / none after | 159 → 109 / 159 / 109 | 0 / 1 / 0 |
| `tupPat` / `tupPatR` | `let (x, y) := o`, push `y`, `l` / `r` later | copy → none / copy | 160 → 110 / 160 | 0 / 1 |
| `someL` / `someLl` | `(Some l, r)`, `match o.fst`, `r` / `l` later | copy → none / copy | 160 → 109 / 160 | 0 / 1 |
| `capt` / `captR` | `o.left` / `o.right` pushed inside a `map` lambda | copy (Captured) | 223 | 2 |
| `rebound` | `let p := o; p.left.push`, `r` later | copy → copy | 159 | 0 (precision, SW-7095's S2) |
| `projLet` / `projLetR` | `let a := o.left` / `o.right; a.push`, `r` later | copy → none / copy | 159 → 109 / 159 | 0 / 1 |
| `matchRec` / `matchRecR` | `match o with \| { left, right }`, push `left` / `right`, `r` later | copy → none / copy | 159 → 108 / 159 | 0 / 1 |
| `ifArms` | `if l.size == 50 then o.left.push else o.right.push` | both → both | 161 | 0 (precision P2: `l` read after the `let`) |
| `passL` / `passR` | `bumpLeft o` / `bumpRight o`, `r` later | copy → none / copy | 161 → 110 / 161 | 0 / 1 |
| `passLUseR` / `passLUseL` | `bumpLeft o`, then `o.right` / `o.left` | none / copy, unchanged | 111 / 162 | 0 / 1 |
| `retR` / `retL` / `retMkL` / `retMkLr` | `mk` returns the `let`-bound literal whole, `mkL` returns `o.left` | unchanged | 160 / 110 / 160 / 110 | 1 / 0 / 1 / 0 |
| `build3` / `build2` | recursive `build` swapping through `let o := {…}` | unchanged | 169 / 166 | 1 / 0 |
| `loopR` / `loopL` / `walk3` / `walk2` | recursive loops through `let o := {…}` | unchanged | 122 / 173 / 276 / 271 | 0 / 1 / 3 / 0 |

Recursive groups are unchanged in every probe. A group that doesn't
settle is analysed with nothing owned, as before. `walk2` is charged
three copies that the machine doesn't make on either binary, so it
predates this lane. I didn't investigate it further.

## Blocking

None.

## Should fix

- **S1. The docs on `Own::Split` and `split_result` are out of date.**
  `consume.rs:917` ("A `let` binding a direct call whose result…") and
  `consume.rs:2425-2428` ("a direct call … `None` for any other value")
  still describe only the call case. Each needs a clause for a record
  literal or constructor application, judged by field. The module doc was
  updated, but see N3.
- **S2. Add a test with two constructors.** The audit pairs cover a
  record (`growLeftRec…`) and the one-constructor `Two` (`growTwoLet…`).
  Nothing covers the `Step::Ctor` entries of a type with several
  constructors, or a path to the constructor the value wasn't built with,
  where the result is `Ok([])`. The probes `dual`, `dualB`, `dualPass` and
  `dualPassL` are the shapes to add as `Pair`s. A tuple would also help
  (`tupF` / `tupS`), since its constructor carries type parameters.

## Precision (follow-ups, not for this lane)

- **P1. Nested literals split only at the first step.** In
  `nestAL`, `{ a = { left = l, right = r }, c = … }` with
  `o.a.left.push` and `r` used later is charged 164, but the machine makes
  no copy (114 would be exact). The entry for `Field(a)` judges the inner
  literal whole. One fix is for `split_ctor` to recurse into an argument
  that is itself a `Ctor` and key the entries by path, up to `MAX_PLACE`.
  `owned_at` would then have to match a path prefix, not a single step.
  That makes this a small design change to `Own::Split`, so it should be a
  ticket of its own if anyone has the shape in real code. Nothing in
  `aoc/` or `games/rogue` is known to have it.
- **P2. The cut is the end of the `let`.** A read of a source between the
  `let` and the change fails that field: `usesLbetween`, and `ifArms`
  with `l` in the condition. SW-7095 has the same limit, which is the
  price of judging at the binding. It is low priority.
- `sameL`, `sameR` and `sumB` are over-charges that the whole judgement
  makes too. In each, the runtime unpacks the dead `o` or never runs the
  arm.

## Nits

- **N1.** `consume.rs:2484`: the `Array` exclusion can't be reached.
  `judge` returns `Ok([])` for `Array`'s constructor before anything
  else, so the whole judgement never fails and `split_result` is never
  called. Delete it, or say in a comment that it's only a guard.
- **N2.** `split_ctor` repeats `judge`'s step choice (`if record(g, d) {
  Step::Field(k) } else { Step::Ctor(c, k) }`, `consume.rs:2269-2274` and
  in the new function). A small `fn ctor_step(g, d, c, k) -> Step` would
  keep the two from drifting apart, and they must agree for the split to
  be sound.
- **N3.** The module doc's new line at `consume.rs:31` is 88 columns
  long, against 74 for its neighbours. Rewrap the paragraph.
- **N4.** When an entry fails, the reason in the warning can change to
  one that reads worse. `again` used to say "used again afterwards" and
  now says "it is a field of a record that is used again afterwards" (on
  `o`). That is accurate, so this is cosmetic.

## Findings worth filing

- P1 (nested literals at full depth), if real code has the shape.
- A warning is missing on indexed types. In `vecR`, the machine makes a
  copy and `.time` charges it (158), but `check` gives no `W-ARRAY-COPY`.
  It is the same on both binaries, so it predates this lane. A `match` on
  a `Vec2` value built in place, whose field is pushed while the source
  is used later, goes unwarned.
- `walk2` is charged three copies that the machine doesn't make (271,
  with `walk2 j (o.left.push 1) o.left`). This is on both binaries and
  worth a look: either the machine's evaluation order avoids the copy, or
  the copy profile misses it.
