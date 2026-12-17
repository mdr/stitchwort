# Review: SW-7126, effects memo reused across inert `let`s

Reviewer: Opus paper lane, 17 Dec 2026. Branch `lane/SW-7126` (0db8c42bb,
ed5e3e6c5, board commits), design note
`docs/proposals/effects-memo-across-lets.md`.

## Verdict

**Approve.** I found no route by which a reused answer can differ from a
fresh walk, and no probe showed a difference: 15 adversarial probes, a
generated 300-line block in four shapes, and the 32 `examples/accept` files
with the most `let`s all give byte-identical `check` output on main's
binary, the lane's, and the lane's with `STITCHWORT_SHADOW_MEMO=1` (no
panics). `dev term` output is identical too, where I compared it. Nothing
blocks the merge. There are two documentation should-fixes and a few nits.

## What I checked

### 1. Every read of a name or of the context is logged

The walk (`walk_from`, `compound_performs`, `call_performs`,
`body_performs`, `passed_args`/`call_param_types`, `passed_parts`,
`dot_performs`) and its callees reach the context only through:

| Route | Accessor | Logged |
|---|---|---|
| call head | `head_type` → `cx.local`, `cx.lookup`, `cx.e.named` | `local_entry` and `scope_position` report under `head()`; a found global goes through `performs_memo::global` |
| parameter defaults | `defaults::of_name` (also from `bracketed_call`) | same, under `head()` |
| receiver of `.f` | `dot::receiver_type_in`, `call_result`, `annotation_type`, `helper_owner`, `failed_receiver`, `unknown_equation` | `cx.local`/`cx.lookup` outside `head()`, so sensitive found or not |
| a variable's type and written type | `cx.types[level]`, `cx.written[level]`, `cx.env[..level]` | only after a logged `lookup` of the same name |
| local methods | `Ctx::local_method` | iterates `locals` by method, then `local_entry(local.name)`: logged |
| decreasing call stand-in | `Ctx::local` → `decreasing_call` | logged as found when it is |
| all names | `scope_names` | `read_all` → counts as a hit (it's reached only from `local.rs` and error text, not from the walk) |
| dictionaries | `arrow_bind::through_dictionary` → `interfaces::local_dictionary` (reads `types` by type, not by name) | not logged, but reached only through `find_quietly`, where every outcome (`Method`, `Err`, not bindable) collapses to `None`: the walk's answer can't depend on it |
| caches | `def_performs_after`'s `caches.performs` (per definition, no context), `scope_index` (an index; the read is still reported) | no context reads hidden |
| expected type | `passed_parts` | not keyed by the memo already (`depends_on_expected`); a chain lookup uses the same key flags |
| metavariables | `Entry.metas/trail`, `holds` | checked on chain hits too (`performs_memo.rs:419`) |

`dot_heads`/`dot_failed` (`dot.rs:2652`) would hide reads, but they're
used only by `prefix_form` (elaboration, `&mut Ctx`), never by the walk.
Instance search isn't reached from the walk. So the claim "a read of a
name the walk didn't log is one that can't change the answer" holds.

### 2. `inert_binding_type` (`effects.rs:3134`) against the note

- Function types, `Comp`, an unsolved metavariable, a definition stuck on
  one: all refused (`comp_parts_at` and `is_comp_type` first, then
  `force` must give `Data`, `Sort`, `Eq` or `Neutral(Var)`). A type alias
  for a function (`type Step = Nat -> {Fail} Nat`) forces to `Pi`: refused
  (probe p2).
- `Data` with metavariable parameters (`List ?a`) is accepted: right,
  since the head can't become a function.
- A record with a function field (probe p3) or a type with an effectful
  method (p1, the lane's receiver example) is `Data`, so it's inert by
  type. It's saved by (a): `r.go b` reads `r` through `receiver_type`'s
  `cx.local`, outside `head()`, which is sensitive whether or not it found
  anything.
- `Neutral(Head::Var, spine)` covers more than the note's "a rigid
  variable": any type stuck on one, such as `F a` or a `match` on a rigid
  `b` whose branches differ. That's still sound. Such a type changes only
  by narrowing, which gives the context a fresh identity
  (`change_wholesale`), and that breaks `extends()`. A `let` slot is never
  its own `Var` (`define` stores the value or a deferred metavariable), so
  a transparent `let T := Nat -> …` can't hide behind `Neutral(Var)`.
- "A data type whose constructor performs": a constructor call is
  `HeadType::Ctor` from a global, so it isn't a binding at all. A *binding*
  of such a type used as a head is `E-NOT-A-FUNCTION` in both binaries
  (p8).

### 3. Chain bookkeeping

- `last_bind` (`check.rs:280`) is set only by `bind` and a named `define`,
  and kept across `set_written` (same binding, its written type, which
  only a sensitive read can see). `extends()` holds only while
  `identity == now`. Identities are fresh and are restored only with the
  same contents (`reset`, `restore_values`), so whenever `identity == now`
  the context really is `before` + that binding. `set_kind`, `alias`,
  `bind_local`, narrowing and `suspend_names` all leave `last_bind` stale,
  which correctly gives `None`. `Saved::restore` starts it as `None`.
- `chains_from`/`chain` (`performs_memo.rs:240`, `:265`): the fresh chain
  starts at the base walk's `last_hit`, and each binding adds its name's
  last sensitive position in that walk. A cached `chains[identity]` may
  go stale (a newer walk recorded in `prev`), but stale means fewer hits,
  never wrong ones. `entry.walk == chain.walk` stops an entry overwritten
  by another walk from being used under the wrong chain, and walk ids are
  never reused.
- `drop_spine` and the "superseded" logic in `finish` only remove entries,
  so at worst they cost hits.
- An epoch change (`catch_up`) clears `entries` but not `chains`/`bases`.
  That's safe: a cached chain names an old walk id, and no entry carries
  that id any more.

### 4. Memo hits inside a walk

`hit()` is called for exact and chain hits (`:391`, `:420`). An entry is
reused only if its `at` is after the base walk's last hit. Every read of
an entry's own part is at or after its `at` (`next()` is `clock + 1` when
the key is pushed, and nothing is read in the loop iteration before
`known`). So an entry whose part contains a hit is never reused. The note
says something stricter (step 4: a walk with any hit records no spine
reads); what's built is finer and still sound. See S1.

Taking the *last* position per name (not every position) is right: some
read at or after `at` exists exactly when the last one is at or after it.
A hash collision only adds reads.

### 5. Entries recorded only while the walk's scope is innermost

Spine entries are pushed only when `reads.scopes == memo.scopes.len()`
(`:518`), and the walk's `Reads` are drained with that scope
(`Scope::drop`). Non-spine entries keep the old log-per-scope lifetime,
which never outlives the `Reads`. A chain whose walk's `Reads` are gone
fails at `finished()`. Spine keys are sub-expressions of a live
expression, so their addresses are stable for at least that scope.

## Findings

### Blocking

None.

### Should fix

- **S1. The note's mechanism step 4 is out of date**
  (`docs/proposals/effects-memo-across-lets.md:119`). It says a walk with
  any memo hit records no spine reads and its entries are used only by
  exact key. The code keeps them and reuses those recorded after the walk's
  last hit (`Reads.last_hit`, `Chain.after`). Reword step 4 to say this,
  with the one-line argument (an entry's part starts at its `at`).
- **S2. Say what "rigid" covers.** The note's (b) says "a rigid variable".
  The code (`effects.rs:3153`) also accepts `Eq` and any type stuck on a
  rigid variable (`Neutral(Var, spine)`). Add to the doc comment or the
  note why that's safe: narrowing changes identity, and `let` slots are
  never `Var`s. Otherwise a later reader may widen it to other neutral
  heads (`Def`, `Meta`), which would be unsound.

### Nits

- **N1.** `performs_memo::read` (`:601`) takes a `borrow_mut` of the memo
  on every `scope_position` and `local_entry` call during elaboration,
  inside a walk or not. That's cheap, but it's a new re-entrancy hazard: a
  lookup made while something holds the memo's borrow would panic.
  `known` already drops its borrow before `inert_binding_type`. A comment
  at `read` saying callers must not hold the memo would help.
- **N2.** `chain()`'s fallback `(0, false)` when `scope`/`types` are empty
  can't happen while `extends()` is `Some`. A `debug_assert` would say so.
- **N3.** Test coverage of the must-miss cases: the reject examples cover
  a bound function and a receiver method. A record with a function field
  (`r.go b`, probe p3) exercises the same receiver route through a field
  projection rather than a method, with a type that is inert by (b). It
  would make a cheap third reject example, since it's the case where only
  (a) prevents a wrong reuse.

## Probes

All in
`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/r7126/`.
Each was run with main's binary (M), the lane's (L), and the lane's with
`STITCHWORT_SHADOW_MEMO=1` (S). All three outputs were byte-identical
every time.

| Probe | Case | Result (M = L = S) |
|---|---|---|
| p1 | `let tick := MkCounter m` shadowing a global `tick`, then `tick.take + b` (dot) | E-ABILITY |
| p2 | `let s: Step := next`, `type Step = Nat -> {Fail} Nat` | E-ABILITY |
| p3 | record with a function field, `r.go b` | E-ABILITY |
| p5 | `let step := m`, then local `def step … {Fail}`, `step b` | E-ABILITY |
| p6 | later `let greet := next` shadowing a function with defaults | E-TYPE-MISMATCH (same) |
| p7 | effect-polymorphic `g: Nat -> {e} Nat`, `let s := g` | E-ABILITY |
| p8 | binding of a data type used as a head | E-NOT-A-FUNCTION |
| p9 | `b \|> s` with `let s := next` | E-ABILITY |
| p10 | `let loop := next` inside recursive `loop` (decreasing-call name) | E-ABILITY |
| p11 | match-arm binder `Some step`, then lets, `step b` | E-ABILITY |
| p12 | destructuring `let (s, t) := (next, m)` | E-ABILITY |
| p14 | `let next := a` shadowing an effectful global, pure and `{Fail}` | accepted; `dev term` identical |
| p15 | inert record binding named like a method, unused | accepted |
| q300 | generated 300-`let` blocks: nested `let` values, `if`s, inert record bindings, a mid-block `let next :=` shadow, ending in a bound function, a receiver method, the shadow, or plain; each in a pure and a `{Fail}` def (`gen2.py`) | `fnPure`, `recvPure` rejected, rest accepted; L 6.1 s vs M 6.9 s |
| q60ok | the accepted q60 defs | `dev term` identical (9.9 KB) |
| sweep | the 32 `examples/accept` files with 8 or more `let`s (`sel.txt`, `sweep.sh`) | 32/32 identical, no shadow panic |

## Not done

No builds or tests; I didn't run the lane's new `nesting` test or the
hash snapshots. I checked no whole project and ran no shadow sweep over
std or AoC: that's for the verifier or Overmind, and a shadow-memo run of
the quick tier would be the strongest broad check of this change.
