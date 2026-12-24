# SW-7732: review of the proof-mark fixes

Reviewed: `git diff main...lane/SW-7732`, commits fa31f08f38 to a7394f0845
(80 files, +1106/−352). Read in full: `crates/core`, the unifier, `Ctx`,
`undo.rs`, and every hunk of the elaborator that is not a plain rename.
Two probes were run on the lane's compiler
(now `examples/accept/proof-parameter-in-constructor-result.sw` and `examples/reject/lambda-parameter-typed-late-is-data.sw`); nothing was built.

**The kernel's behaviour does not change.** `crates/core` gains three
public functions and one import; no existing line of it is altered and
nothing in the kernel calls the new ones.

## Verdict

**Merge after small fixes** (section 5). None of them is a soundness
matter, and none needs a design change.

I found no way for the elaborator to read a variable as a proof when it
isn't one, as long as the values compared belong to the context the
unifier was made from. That condition is the one new thing to keep in
mind, and the worst it can do if broken is narrow (section 1.6).

## 1. Can a variable be read as a proof that isn't one?

The late mark is `value::mark_of_type` of `cx.types[level]`, asked each
time, for a variable whose own mark says "unknown" and whose level is
below the context's length. It is the function `Ctx::bind` uses, so the
answer is the one a later binding of the same type would get.

A decided answer comes only from a sort: an equation, a data type's sort,
a `Sort`, a function type's codomain, or a head's type applied to its
arguments until it is a sort. Sorts here are `Prop` and `Type n`, with no
universe variables, and a type's sort doesn't change when unknowns in it
are solved. So a decided answer never flips; only "unknown" turns into
one.

| Case | What happens | Damage |
|---|---|---|
| 1.1 The type is still an unsolved unknown | "unknown": compared by shape, as on `main` | A good program can be refused if the comparison runs before the type is solved. `main` refuses it always; this is order-dependent, not new |
| 1.2 The type is solved later to a proposition | "proof" from then on | None. The kernel gives the lambda's binder the same mark from the function type's domain |
| 1.3 The type is solved later to data | "not a proof"; compared by value | None. `examples/reject/lambda-parameter-typed-late-is-data.sw`: `q n` against `q m`, and `q n` against `q 1`, are still refused, with the right message |
| 1.4 A type variable `x: a` | `a: Prop` gives proof, `a: Type` gives not; `a` of unknown sort gives unknown | None. A context variable isn't instantiated, so the sort can't move |
| 1.5 A universe-polymorphic binder | Doesn't exist: `Sort` is `Prop` or `Type n` | None |
| 1.6 A level reused after its binder is left, or a value from another context | See below | A wrong error, or another candidate picked; never a wrong proof |
| 1.7 A snapshot restored while a mark was read | Nothing is stored. The unifier borrows the context for the whole call, so the context can't change under it; a solution taken back inside the call is seen by the next question | None |

**Is the typed unifier held across a binding?** No, and it can't be:
`u_typed` borrows `&self`, and binding needs `&mut self`, so the compiler
refuses it. All 13 uses build it in the call's argument. The thirty
callers that keep `cx.u()` across a binding have no types and behave as on
`main`.

**Do the unifier's own binders collide with the context's levels?** No.
Every typed call passes `cx.level()`, which is the length of `types`, so a
binder the unifier opens is at or above it and is never looked up. The
walk inside `mark_of_type` opens its binders a million levels up.

**Queued comparisons** (`queue.rs`) resume in the context saved with
them, so the types are the right ones.

### 1.6 A variable that isn't the context's

The lookup trusts that an unmarked variable below the context's length is
the context's. Two things can break that: a value built under a binding
since reset, kept, and compared after another binding took the level; and
a value from a walk that counts from 0 (the derive code, `interfaces.rs`)
handed to a context's comparison.

The damage is limited by rule I's own precondition, that the two values
have one type. If the other side is really a proof, so is this one, and
"equal" is the right answer however the mark was found. A wrong answer
needs both sides to be misread: two different foreign variables, each at
a level where the context has a proof. Then the elaborator calls two
values equal that aren't. If that reaches a term, the kernel refuses it,
with an error from the wrong place (a wrong error). If it only picks
between candidates (an overload, an instance, a hint), a different
well-typed candidate can be chosen, or a good program refused. A wrong
proof can't get through.

I looked for such a caller among the 144 unmarked sites and found none
that reaches a typed comparison with foreign levels. The walks from 0 use
`Elaborator::unifier`, which has no types. I didn't follow every one of
the `cx.unify` callers (several hundred), so this is "none found", not
"none".

One site does compare an unmarked copy of a context variable through the
typed unifier, and its behaviour changes (section 3).

## 2. The kernel

Only additions:

- `Ctor::field_vars(base)`: the code `enter_branch` had inline, moved.
  The kernel's own branch code is untouched and doesn't call it.
- `Closure::open(g, level, mark)`: `apply` to `Value::var_marked`.
- `Value::var_unmarked(level)`: the same body as `Value::var`.

The one removed line is the `use` that gained `ProofMark`. Nothing the
kernel accepts or computes can differ. The elaborator's direct calls of
the kernel's `conv` now see more marked variables; the kernel's tripwire
for a proof against data fires only in its own checking
(`g.machine.kernel`), so those calls get "different", as they should.

## 3. The sweep

All read once.

- **The 131 renamed lines** are `Value::var` to `Value::var_unmarked`
  with nothing else on the line. I checked this mechanically (each hunk's
  removed text, renamed, equals its added text), so no level moved.
- **The 44 walks** each take the mark of the `Pi` they just matched, and
  the level they used before. None takes another binder's mark or domain.
  A binder's mark is right for its variable whatever level the walk
  counts from, so the walks from 0 are safe too.
- **The context reads** (`cx.env[level]`, `cx.fresh_var`, `cx.last_var`,
  17 new): each index is a level just bound or one found in the context,
  so none can be out of range. `cx.fresh_var(&a)` is called before the
  binding of `a` in both places, as it must be.
- **`cases.rs` 1235, 1301, 1444, 4372**: `cx.env[level]` is the variable
  itself except for a `let`'s slot, where it is the `let`'s value. On
  `main` those sites asked about a variable no value mentions. I think the
  new reading is the better one, but didn't run a `cases` on a `let`'s
  name to see.
- **`families.rs` 217** compares each parameter of a constructor's written
  result with `Value::var_unmarked(i)` through `cx.unify`, which is now
  typed. For a type with a proof parameter, a result that names another
  proof is now accepted (`examples/accept/proof-parameter-in-constructor-result.sw`):

  ```
  type T (p: Prop) (h: p): Nat → Type =
    | Mk (h2: p): T p h2 0
  ```

  `main` refuses it: "`Mk`'s result must be `T p h` applied to its
  indices". The kernel accepts the new reading, rightly: `T p h2` is
  `T p h` by rule I. It is the same class of bug the lane set out to
  mend, but it is a change to what is accepted that the note doesn't
  list.

## 4. Cost

One question costs a read of the variable's type: an `Rc` clone, a
`force`, and a match on the head. A function type is walked to its end
(at most 32 binders, one closure applied for each); a type that is a call
has its definition's type applied to its arguments. It doesn't grow with
the context's depth or with a record's size: the lookup is an index, and
it follows at most one more variable (the type's own head).

It is asked for an unmarked context variable on the left of a comparison.
There are more of those than "typed late" suggests, which is why a third
of declarations move:

- parameters of lambdas written without types (their type was unknown at
  the binding), even after it is solved to data;
- variables whose type has a projection or a cast (`x: s.Carrier`), which
  stay unknown for good;
- every context variable in a value evaluated again from a term with an
  unmarked environment: `unify::afresh`, the zonk functions, and others
  among the 144. Those lose their marks on `main` and the lookup now
  gives them back, which is a gain as well as a cost.

The shape that asks over and over is a large term that mentions one such
variable many times, compared many times: a long body under an unannotated
lambda, or a goal evaluated afresh that names a hypothesis with a long
function type (twenty binders walked for each mention). Each answer stays
small next to the comparison it sits in, and when it says "proof" it saves
the comparison of the arguments. I see no shape where it multiplies.
User code with many unannotated lambdas (the AoC days) will ask more than
`List/Filter.sw` does; that is worth one measurement by the verifier or
Overmind, not a change now. If it ever shows, the note's remedy is right:
keep the answer per level while no solution has been taken back.

## 5. Small fixes

1. `Unifier::types`'s doc says the unifier was made by `Ctx::u`. It is
   `Ctx::u_typed`.
2. `families.rs` 217: compare with `cx.env[i]`, and add the program above
   as an accept example, with a line in the note's "What it should do".
   (Or keep the old refusal on purpose; then say so. I'd accept it.)
3. Add the data-typed-late probe as a reject example. The tests added pin the
   direction that was broken (a proof read as unknown). Nothing pins the
   dangerous one: a parameter typed late as data must still be compared
   by value.
4. `late_mark`'s doc should state the condition from 1.6 in a sentence:
   a variable below the context's length that isn't the context's is
   misread, and what that costs.

## Not done

- No build, no tests, no timing. The lane's compiler (built 23:27, before
  the last commits were rewritten at 00:05) was used for the two probes;
  it has the late marks, since the lane's own example checks on it.
- The callers of `cx.unify` weren't followed one by one for stale or
  foreign values (1.6).
- `main` has moved since the lane's base; hash snapshots after merging
  are the verifier's.
