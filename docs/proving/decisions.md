# Decisions and finite types

Part of the [proving guide](../proving-guide.md): `auto`, decision records, `byDecision` and `Finite.check`.

- **`auto`** isn't a proof term: it is the compiler filling an `[auto h: P]`
  argument, from evidence given by name, a hypothesis in scope of exactly
  that type, or a decision procedure (DESIGN.md "`auto` and `Decidable`").
  Its search stops after 8 levels of nested decisions; past that, pass the
  proof (`d.sound byComputing`), as the roguelike did for its 7th key
  (games/rogue/PROOFS.md:192). An `if h: …` puts `h` in scope for `auto`.
- **A decision is a record**, `{ holds: Bool, sound: holds = True → p,
  complete: p → holds = True }` (D3483, SW-2746). Build one test first,
  `{ holds = Nat.equal m n, sound = …, complete = … }`, so that `==`
  computes to the test, or with `Decidable.yes h` and `Decidable.no r`
  (`import Std (Decidable)`). To split on one, write `if h: p then … else
  …`: `h` is the proof of `p` in the first branch and its refutation in the
  second, and nothing in the goal is rewritten. To refine a goal or
  hypothesis that has an `if` on `p`, match on the test: `match e: x < y
  with | True => … | False => …`, where `e` is the proof in the `True` arm.
  A hypothesis `e: (x == y) = False` becomes `x ≠ y` with
  `DecEq.soundFalse x y e` (or `Decidable.refute d e`), and `e: … = True`
  becomes `x = y` with `DecEq.sound e` (or `d.sound e`). `d.holds` is the
  `Bool` a decision stands for. A goal that holds the decision itself (the
  `if h:` of a program whose branch uses `h`) splits by a `match` on the
  record, `| { holds = True, sound = s, complete = _ } => … s byComputing …`, or,
  when that is refused (`E-MATCH-MOTIVE`: the decision computes to its
  fields), by a `match` on what its test waits for (`match h: cave.height
  with | Zero | Succ _`; `aoc/src/Aoc/Year2021/Day15/Proofs/Levels.sw`).
  Where `p` is known, `rewrite` with its proof goes to the `if h: p`'s first
  branch, and `cases` splits on the test, also where the branch uses `h`
  (`examples/accept/rewrite-if-branch-uses-proof.sw`).
  Inside a `decreasing` function's `if h:`, `match induct (f args)` splits
  along the function's cases, `| eqIfTrue … | eqIfFalse …`
  (`aoc/src/Aoc/Year2026/Day08/Proofs/Correct.sw`, `Seed.letterAtInside`).
- **Make a lemma's parameter `[auto …]` when every caller has the fact in
  scope.** A lemma used only where a fact is already known (an `if`
  condition, say) takes it as `[auto outside: ¬(position < seedLength)]`, so
  program call sites stay clean: `sourceBelow seed.letters.length position
  seed.long`, with no proof argument, in Day 8's `Seed.letterAt`. Program
  code that reads well is worth some cost to the proof (Matt's preference,
  SW-6484).
- **`byDecision`** (`import Std (byDecision)`) is Lean's `by decide`: it
  proves a closed proposition by running its decision procedure. False is
  `E-AUTO-FALSE`; stuck on a variable is `E-AUTO-STUCK`, so split the
  variable with `cases` or use `Finite.check`.
- **`Finite.check p byComputing x`** proves `p x = True` for every `x` of a finite
  type by computing `p` on each value of `Finite.all`. Put several variables
  in one record or pair. It is the way past `cases`' 64 cases: 2^10 values
  take about 0.1 s, 2^16 about 12 s (`examples/accept/finite-check.sw`).
  Data types without recursion or `Nat` fields get `Finite` derived.
- **Deciding a fact over a finite type by computation.** A fact about every
  constructor of a type like the formatter's `Tok` (about 60) is one
  `Finite.check`, not a lemma per constructor or a 60-arm `match`. Write the
  fact as a `Bool` that is true when the hypotheses fail or the conclusion
  holds, check it, then rewrite the hypotheses into the result:

      theorem within1Not ∀ (kind other: Tok) (without: other.within1 = False) (within: kind.within1 = True):
          (kind == other) = False :=
        let checked := Finite.check (((kind, other)) => !kind.within1 || other.within1 || !(kind == other)) byComputing (kind, other)
        Bool.notTrue (kind == other) (rewrite within, without at checked then checked)

  This one lemma (`Syntax.SettleProofs.within1Not`, 3,600 pairs) replaced
  three, one per excluded kind; each use passes the excluded constructor and
  `byComputing` for `without`. Prefer a parameter (`other`) over a lemma per
  constructor, and put several variables in one pair.
