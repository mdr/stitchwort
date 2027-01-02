# The order of work

Part of the [proving guide](../proving-guide.md): each step in full, with the commands and what they print.

1. **State it with `?` first, and read the goal.** Write the statement with
   `?` as its proof, then `stitchwort check`. The checker carries on past
   `?` and prints what goes there:

   ```
   import Std (List)

   theorem lengthAppend ∀ (xs: List Nat) (ys: List Nat): List.length (List.append xs ys) = List.length xs + List.length ys :=
     match xs with
       | Nil => byComputing
       | Cons x rest => ?
   ```

   ```
   [GOAL] Warning: in `lengthAppend`
      │                      ╰── ys: List Nat
      │                          x: Nat
      │                          rest: List Nat
      │                          ⊢ ([x, ..rest] ++ ys).length = [x, ..rest].length + ys.length
      │                            computes to Succ (rest ++ ys).length = rest.length + ys.length + 1
   ```

   The goal is shown as written. Where it computes further, the line
   `computes to` shows how far
   ([tactics.md](tactics.md) says what `rewrite` and `match` search). A declaration with a `?` is
   unfinished, not wrong: later declarations can use it by its type, so you
   can state lemmas with `?`, use them in the main theorem, and prove them
   afterwards. `check` reports an open `?` as a warning and still
   succeeds; `check --strict` fails, and so does `audit`
   ([syntax.md](../syntax.md#goals-)). `check --index -` gives the same goals
   as JSON.
2. **Search for counterexamples early**, before spending time on a proof:
   `stitchwort check --counterexamples --verbose NAMESPACE`. It tries up to
   10,000 inputs per theorem, proved or not. The verdicts, as printed
   (run on a scratch file):

   ```
     ✗ subAdd       counterexample: a = 0, b = 1
     ! vacuous      gave up: the hypotheses held in 0 of 10000 cases (if they contradict each other, the theorem is vacuous)
     ~ addSub       none in 10000 cases (sizes up to 98; evidence, not a proof)
     - sortedShort  gave up (hypotheses true in 526 of 10000 cases)
   searched 4 theorems for counterexamples: 1 false, 1 with none found, 2 gave up (1 with the hypotheses true in no case), 0 inconclusive, 0 not applicable
   ```

   - `✗` **counterexample**: the statement is false. Fix the statement (or
     the program), not the proof.
   - `!` **hypotheses held in no case**: `theorem vacuous (n: Nat) (h: n + 1 = 0): n = 42 := arithmetic`
     checks, and proves nothing. Printed even without `--verbose` when the
     proof checked. Narrow hypotheses (a list of exactly 50 elements) can
     also hold in no case; read the statement and say which it is.
   - `~` **none found**: evidence, not proof. **Weak evidence** is a `~`
     whose hypotheses held only for small inputs, or for which only a few
     different values of a type were found, and it can hide a false
     statement. This one is false (an increasing list of 30 elements), yet
     the search found nothing (`examples/goals/counterexample-weak-evidence.sw`):

     ```
       ~ shortIncreasing  none in 10000 cases (evidence, not a proof), but the hypotheses held only for inputs of up to 4 constructors of the 40 made: weak evidence, unless they allow no larger ones
     ```

   - `-` **gave up** (the hypotheses held in under 1 case in 10),
     **inconclusive** (out of steps), **not applicable** (a function
     parameter, an indexed type, `Exists`, …): the search says nothing
     either way.

   A failing proof, or a `?`, also gets a counterexample note when the
   search finds one ("this statement is false; a counterexample: …").
3. **Small lemmas.** A lemma over any `keep` function, then instantiated,
   checks where the same fact about the real, large function blows up
   (aoc/NOTES-2024.md:1497–1500). A lemma stated for any list that has a
   property, instantiated once at the end, avoided a 130,321-element list
   being computed (aoc/NOTES-2024.md:7290–7298). One fact per lemma also
   makes `arithmetic [lemma …]` and `cases then t` easy to feed.
4. **`stitchwort test` for programs.** Tests are run-time checks of closed
   `Bool` expressions, not proofs. Use them for parsers, examples and the
   puzzle answers; prove the rest. Results are cached; `--no-cache` runs
   them again.
5. **The check cache.** `check`, `test` and `run` reuse checked
   namespaces from `.stitchwort/cache` in the project folder, keyed by the
   source, its dependencies and the compiler. A namespace is the name on the
   file's `namespace` line, not its path: `tools/fmt/src/Syntax/LexProofs.sw`
   declares `namespace Syntax.LexProofs`, so that file is checked as
   `check Syntax.LexProofs`; find the line with
   `grep -m1 '^namespace' FILE`. A warm check of a proof
   namespace takes about 0.25 s, a cold one seconds (agentic-proving.md §6).
   Hits are trusted without the kernel checking them again
   ([check-cache.md](../proposals/check-cache.md), stage 3). Within a
   namespace that changed, each theorem's proof, and each definition, data
   type, instance and test, is reused on its own when nothing it read
   changed (the definitions, lemmas, names and instances it looked at), so
   editing a definition re-checks only what read it, wherever that is.
   Statements are always checked again. Use `--no-cache`
   to time a check, and if you suspect a stale answer.
   **After an update to Stitchwort** every entry is a miss for a plain
   `check`: the new build hasn't checked anything yet. `check --carry-over`
   also uses the earlier build's entries from the same source, when the
   update left the kernel side (`crates/core`) alone, and its last line
   says how many namespaces were carried over. Quote that line in a
   report: the kernel accepted those proofs, but the new elaborator hasn't
   confirmed the statements still read the same. Lanes that change the
   compiler don't use it. `STITCHWORT_CARRY_OVER=1` does the same, but
   only in a terminal, so agents pass the flag. The editor always carries
   over, and shows a message saying how much
   ([check-cache-across-updates.md](../proposals/check-cache-across-updates.md)).
   **Editing a namespace many others import.** A change in `Fmt`
   (`tools/fmt/src/Fmt/Meaning.sw`) makes the next check recheck every
   namespace that depends on it: the whole `tools/fmt` project took 5:18
   after that edit (19 Nov 2026; 5:27 from an almost empty cache, so about
   six minutes), while the round after is fast again (2.5 s). Plan edits to
   such roots together, not one at a time.
   **The loop for one theorem in a big namespace (SW-4197).** The cache is
   per namespace, so editing any theorem makes `check NAMESPACE` check the
   whole namespace again. Measured with a release build, warm (tools/fmt,
   19 Nov 2026): a one-line edit in `Syntax.ReadBackHungApp` (7 theorems,
   661 lines) costs 14 to 15 s to `check`; `check --only
   Syntax.ReadBackHungApp.appAnyHung` costs 1.8 to 5 s for the theorem
   alone, about 1.4 s of it loading the namespace's 17 dependencies from
   the cache. On a cold cache it still loads and checks that whole
   dependency closure, so the first run can take 30 s or more (74 s for
   `appAnyHung`, 19 Nov 2026). A warm, unedited check is 0.6 to 0.9 s. So
   while editing a theorem, run `stitchwort check --only NAMESPACE.theorem` (the output
   says how many theorems were NOT checked), and run the plain `check
   NAMESPACE` once at the end (and before the report), since only that
   checks every theorem. Two limits: `--only` checks the theorems it
   names and those they use, so it doesn't see what a later theorem in
   the file breaks; and after editing a namespace, checking a namespace
   that uses it (`--only Down.thm`) still checks the edited one in full
   (22 s for `ReadBackHungFull` after an edit in `ReadBackHungApp`),
   because only the namespaces you name are pruned. Naming the edited one
   too (`check --only Down.thm Up`) prunes both, but saves nothing when
   `Down.thm` needs all of `Up`'s theorems (it did, 23 s). Edit and check
   the theorem in its own namespace, and check downstream ones at the end.
6. **Work in a scratch file** for experiments (a lemma's shape, an error you
   don't understand), outside the repo or in the scratchpad, checked with
   `stitchwort check file.sw` (file mode: only `Std` is visible).
7. **Comment sparingly, with one exception: the proof idea** (D3657, Matt,
   16 Nov 2026). A theorem's statement is usually its doc: give it a `--|`
   doc only to say which part of the spec it covers or why a hypothesis is
   needed. Inside a proof, a `--` note is for what the proof can't show, such
   as why a lemma is stated more generally or why a definition is `opaque`
   ([rules.md](rules.md), rule 4). Don't narrate the steps
   ([syntax.md](../syntax.md#what-to-write)). The exception: a theorem whose
   proof runs over about 15 lines ends its doc with the **proof idea**, one
   or two sentences naming the induction, the key lemma or the invariant
   (a sketch of the shape, not a real theorem):

   ```
   --| The first row of the region after reading the bits is their value: by
   --| induction on the bits, where each letter halves the region and the
   --| first row gains the bit's value.
   theorem regionFirstRow …
   ```

   A proof is hard to make read as itself; the idea says which proof it is,
   so a reader can follow the detail, and a repair can check that the plan
   still holds. It names the plan, not the steps: "by induction on `xs`;
   the cons case uses `lengthAppend`" is an idea, "rewrite with `addComm`,
   then …" is narration.
8. **State, don't chain** (D3656, Matt, 16 Nov 2026). Every fact a proof
   passes through should be on the page where a reader, or an agent
   repairing the proof, can see it. Two parts:
   - A chain of two or more equalities (or `↔`s) is a `calc`, one line per
     step, not `Eq.trans a (Eq.trans b c)`, `Iff.trans h (Iff.trans k l)` or
     `(a.trans b).trans c`. `stitchwort lint`
     has a hint (`L-PROOF-CHAIN`) for `trans` nested two deep, however it is laid out, and the fix is
     the `calc`: the intermediate terms are the ones the nest left out. A
     single `Eq.trans a b` is fine.
   - A `rewrite` run of more than about three rules, or one whose result a
     later step depends on, passes through a typed `let` (or an ascription)
     that states the fact reached: `let reached: a + b = b + a := rewrite …`,
     then the rest. A change to a rule then breaks at the stated fact, with
     a goal to compare, not three steps later.

   Existing proofs move over when they are next touched, not in a sweep.
9. **Name or leave out a lemma's arguments** (extends D2367 to proofs). An
   argument that unification fixes is `_`, or implicit in the lemma's
   statement: `Nat.addComm _ b`, not the whole term again. A lemma call with
   more than about four arguments left explicit names them,
   `lemma (tree := later) (rest := k) h`, so a reordered parameter
   fails at its name, and a reader can tell which argument is which.
