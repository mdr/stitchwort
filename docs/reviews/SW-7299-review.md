# SW-7299 review: derived field readers as casts of one getter

Opus review lane, 19 Dec 2026, of `lane/SW-7299` at f8924f489f
(`crates/elab/src/derive.rs`, `docs/proposals/derived-linear.md` "As built
(stage 1)"); the 150 snapshot files are hash re-records and weren't read.

## Verdict: merge

No counterexample. Every derived declaration that main makes has the same
type on the branch, for every shape derivers accept (358 declarations over
14 types, below). The new declarations are checked by the kernel, which is
unchanged, and use only documented rules: `NumCase` substituting its number
through the context, and rule K for casts into data. Spot checks of seven
derived-heavy examples show no change in elaboration or kernel time.

Two things for the verifier, not fixes:

- The lane's binary (`target/release/stitchwort`, 06:42:06) is older than
  the committed `derive.rs` (06:42:45). I rebuilt the binary from f8924f489f
  and ran every probe on that build. The hash snapshots might have been
  recorded with the earlier build, so the verifier's `hash_stability` run
  should be the one that settles them; if the last edit was only
  formatting, nothing moves.
- Nodes go up 3 to 10% on small types (finding 1), with no time cost.

## Method

Binaries: main's `target/release/stitchwort`, built at 06:08 from a main
whose `crates/elab`, `kernel`, `syntax` and `driver/src` haven't changed
since 05:39 or between the merge base bf7ed35b49 and `main` (only `crates/rt`
and tests did). The branch's was rebuilt in the worktree from f8924f489f.
Probes are in the scratchpad folder `sw7299r/` (`p1/Shapes.sw`, `p2/Univ.sw`,
`p3/Msg.sw`).

To list the derived names, I generated about 19 K candidates per probe:
each type, prefixes `%` and `%m1%` to `%m4%`, the known member names, and
for each constructor `%k`, `%k%at`, `%P%k`, `%pack`, `%unpack` and
`%packSel` for k up to 3. Then `dev term --type` printed every one that
exists, on both binaries, and a script compared the `type:` and `value:`
lines name by name.

## 1. Statements

| Probe | Shapes | Main's names | Types differing | New on branch |
|---|---|---|---|---|
| `p1` | value parameter with a proof field over a data field and the parameter (`Bounded (limit)`: `Within (n) (ok: Nat.leq n limit = True)`); nested containers (`Rose a` in `List`, beside `Option a`); a record container with a proof field over a type parameter (`RoseW`/`W`); a recursive type with a parameter (`Tree a`); a mutual pair (`MTree`/`Forest`); implicit fields first, between and last (`Mid`); a proof field between data fields (`PF`) | 222 | 0 | 30 (`%F`, `%get`, `%C%packSel`) |
| `p1` | `Dial (n)`: a data field whose type uses the parameter (`b: Bounded n`) | 20 | 0 | 3 |
| `p2` | `Mix a`: parameter in a field and in a container field (`List a`) | 26 | 0 | 4 |
| std | `Std.Either`, `Std.Omega.NTerm` (six constructors, recursive), `Std.Map.Tree` (five fields, parameters) | 90 | 0 | 15 |

That makes 358 declarations, none with a different type. The 30 `value:`
differences in `p1` are the expected ones: the data fields' `%C%k%at` and
`%C%pack`. The `at`s of proof fields (`Bounded.%Within%1%at`,
`PF.%P1%1%at`) and every `%C%k` print the same value, as the design says. A
proof field's statement still mentions the earlier field through its `at`
call: `Bounded.%Within%1%at : … → Bounded.%Within%0%at s h ≤ limit`, the same
on both binaries. That is what the lane's change to how `at` types are
computed (variables first, `at` calls substituted afterwards) was for, and
it works.

Shapes that no deriver accepts, so there is no statement to compare:

- **Indexed families.** Every deriver refuses them (`derive.rs` 627, 722:
  "has indices").
- **Dependent data fields.** `D1 (n: Nat) (b: Bounded n) (m: Nat)` gets
  nothing derived on either binary ("the type of the field `b` of `D1`
  depends on an earlier field, which `==` isn't derived for yet"), and `dev
  term` finds no `Dep.%D1%k%at`.
- **Fields above `Type`.** No universe polymorphism (core.md: "Numbered, no
  polymorphism, no cumulativity"). `type H (a: Type 1): Type 1 = | HA (x: a)
  (n: Nat) | HB (m: Nat)` gets no derived members on either binary.

So `read_by_tag`'s checks on sort and dependency are defensive today. If a
later deriver admits such fields, they fall back to the refuting `at`, which
is the old form.

## 2. Computation

- **On constructors.** `%C%k%at (C xs) h` is `J (y q => T.%F y k) (T.%get k
  (C xs)) h`. Its ends are `T.%tag (C xs)` and `c`, which are equal, so rule
  K gives the base, `T.%get k (C xs)`. That opens on the constructor and
  then on the number `k`, giving `x_k`. The probes prove these by
  `byComputing`: `Rose` `==` and `Ord.compare` through `List`; `Dial` `==`
  with a proof field inside; the implicit fields of `Mid`;
  `Ord.compare (XA n x ys) (XB "a") = Less` with every field open (`p2`).
  The derived laws are applied as well: `DecEq.sound`, `.read` and
  `Ord.trans` on `Tree Nat`, `Forest`, `MTree`, `PF` and `Mix Nat`. Both
  binaries check all of these.
- **Stuck tag.** With `s` a variable, the cast is stuck on `tag s = c`, as
  the old `case s` was. A stuck cast is compared by its ends, motive and
  base, never by its proof (core.md, "Two stuck casts"), so `at s h1` and
  `at s h2` are still equal. The derived proofs that work on open values
  (`%sameIff`, `%sameReads`, `%etaAt`, the `Ord` laws) are checked by the
  kernel every time a type is declared, and they check for every probe type.
  Messages for false goals over open derived values (`p3`: three false
  theorems about `Ord.compare` and `==` on a variable or open fields) are the
  same text on both binaries, byte for byte, so goals don't show the `J`
  forms.
- **Speed.** `check --timings=all`, three runs each, warm cache, (file)
  unit:

  | Example | elab ms, main / branch | kernel ms | nodes | decls |
  |---|---|---|---|---|
  | derive-many-constructors | 82-91 / 83-101 | 15-16 / 14-18 | 18548 / 19119 | 146 / 155 |
  | mutual-data-derived | 142-175 / 138-146 | 27-44 / 27-29 | 35011 / 37181 | 458 / 487 |
  | nested-data-shapes | 205-208 / 208-224 | 47-48 / 46-48 | 60301 / 63530 | 771 / 822 |
  | eqeq-data | 88-93 / 83-88 | 16-18 / 15-16 | 20203 / 21269 | 244 / 258 |
  | derive-ord-data | 46-66 / 43-45 | 9.5-10 / 9.2-9.5 | 12205 / 12648 | 124 / 132 |
  | nested-data-induction | 180-183 / 177-182 | 44-45 / 42-43 | 55825 / 59179 | 571 / 621 |
  | shared-field-update | 98-99 / 100-105 | 16 / 16-17.5 | 20727 / 22784 | 225 / 239 |

  Times are within noise [measured]. Nothing got stuck or slower.

## 3. Dependent data fields

`T.%F t k` gives a field's type from the tag and `k` alone, so it can't
express a field whose type depends on an earlier field. `read_by_tag`
leaves such a field out: it must not be erased, must have sort `Type 0`, and
its type must mention no earlier field (`ctor.fields[k].1.mentions(i)` for
`i < k`, where earlier fields are the innermost variables). Such a field keeps the
refuting `at`, and `%pack` keeps the old match unless every field of the
constructor passes. As section 1 says, no deriver admits a dependent data
field today, so the fallback for data fields is never reached. The fallback
for proof fields is reached, and it is correct (`Bounded`, `PF`, `RoseW`'s
`W`).

## 4. Kernel

Nothing changes in the kernel, and every new term goes through it. I checked
the de Bruijn indices of the generated terms by hand against the contexts in
the code comments: `F`, `get`, `cast_field`, `pack_sel_type`,
`pack_sel_body`, `pack_sel_call`, and the `instantiate` loop for `at` types.
The `instantiate` loop's call for field `j` is built at depth `np + 2 + j`,
and that is right. The new terms rely on these rules:

- **`NumCase` with its number substituted through the context and the
  goal** (core.md, Case trees). `packSel`'s arm `c` needs `h : tag r = t` to
  become `tag r = c`. Each `NumCase` is in the case tree (the bodies of `F`,
  `get` and `packSel`, below the entry lambdas and inside `Case` branches),
  and each has at least one arm: an empty `inner` or `reads` is never built,
  and `outer` being empty returns `None`.
- **Rule K** for casts into data. The motive `y q => F y k` has sort `Type`,
  and `F` only produces types in `Type 0`, never a proposition, because
  fields of sort `Prop` are left out. So the kernel's end annotation and
  rule K apply. This is D3721's rule, already in core.md.
- **Limits.** `F`, `get` and `packSel` contain `NumCase`, so they are
  limits: a stuck call is compared by its arguments, and G8 is a known gap.
  This can make conversion less complete, never less sound, and every
  derived proof and every probe still checks.

I found nothing the kernel accepts that it shouldn't, and no term that
depends on a conversion the kernel lacks. `%C%k`, which the derived `==`
and `<` run through, is unchanged. `at` and `pack` appear only in proofs
(`Eq.cong` of `unpack`/`pack`), which are erased, so runs and JS extraction
see nothing new.

## Findings (not blocking)

1. **Small types pay a little.** On the examples above, nodes go up 3 to
   10% and declarations by 9 to 51: an `F`, a `get` and a `packSel` per
   constructor. Times don't change. A constructor-count threshold for the
   family (casts from about 8 constructors up) would remove this, but
   wouldn't change any result. Low priority.
2. **Defensive paths are untested.** A data field above `Type` or with a
   dependent type reaches `read_by_tag` only if some deriver admits it, and
   none does. A comment saying so in `read_by_tag` would stop a reader from
   looking for the case.
3. **The guard test measures nodes only.** `derive_cost` guards nodes, not
   steps or time. That is fine for a guard, but it means the missed
   prediction (14.9 s, not 6.5 s) is recorded only in the performance log.
