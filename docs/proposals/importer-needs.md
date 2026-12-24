# Loading only what an importer needs (SW-6115)

**Status:** design note, 5 December 2026, for Matt's decisions (D3976 to D3978, at the
[end](#8-decisions-for-matt)). A paper lane: I read the code at `8cee059d7` and ran nothing.
Marks: **[read]** I read it in the code (file:line); **[measured]** someone measured it (the
source is named); **[estimated]** my reasoning, not confirmed; **[recalled]** a fact about
another system from memory, not looked up today.

It builds on [parallel-checking.md](parallel-checking.md) §10 (the stated theorem, an entry's
parts A and B, loading without proofs), [sealed-theorems.md](sealed-theorems.md) (no
declaration sees a theorem's proof), [interface-digest-cache.md](interface-digest-cache.md),
[cold-std-check.md](cold-std-check.md), [std-import-cost.md](std-import-cost.md) and
[core-cache.md](core-cache.md), and doesn't repeat them.

## 1. In short

**The problem.** Today a std file's *proofs* decide what its importers load. On 5 Dec the AoC
session proved one recursive step of `List.replace` with `arithmetic`; from then on every
program that imported `List` also loaded `std/Int` and `std/Omega` (about 109k nodes), and
the `check-closed-*` benchmarks rose 345% in steps, peak heap 4.9 to 17.3 MB **[measured,
Overmind's bisect, commit `6ab15fbaa`]**. The fix was to stop using the tactic there
(SW-6109); SW-6022 was the same story. So authors are learning "don't use a good tactic
early in std", which is the wrong lesson.

**What it actually costs a user today.** Almost nothing warm, about a second cold:

| program (release CLI, 5 Dec, orchestrator) | warm cache | `--no-cache` |
|---|---|---|
| `import Std (List, Nat)`, `def main: Nat := [1,2,3].length` | 0.06 s, 57 MB | 1.10 s, 174 MB |
| same, plus a theorem proved by `arithmetic` (loads Omega) | 0.05 s, 52 MB | 0.83 s, 162 MB |

**[measured]**. The benchmark jumped because it checks the library *from source* in a fresh
session every time (§5), which a user pays only on a cold cache.

**Matt's question: should importing a std file cost anything for what its proofs used?**
No, and with three changes it won't (warm), and it will cost at most once per cache fill
(cold):

1. **Proofs inside definitions become separate sealed theorems**, as Lean does
   (§3.2). Then everything a proof mentions lives in the entry's proof part.
2. **A std file's "interface needs" are worked out apart from its proof needs**, from the
   source, and a program's view of the library (what `auto` may use) follows the interface
   needs only (§3.3).
3. **A cached std file is replayed without its proofs** where nothing reads proofs, loading
   only its interface needs first (§3.4). This is parallel-checking §10.4's "plain check
   loads without proofs" extended to std files and to what is loaded *before* them.

**What it should do.** With the old `List.replace` back, a warm program importing only
`List` and `Nat` loads no `Int` or `Omega` file, and holds the same declarations it holds
today with SW-6109's lemmas **[estimated]**. Editing a `decreasing` proof no longer changes
the definition's hash. Cold, the file's own check still elaborates `Omega`, once per cache
fill; §4 says what makes fills rarer.

## 2. How std is loaded today, and exactly why `List` pulled in `Omega`

Lazy loading is by *file* and is driven by *source references* **[read]**:

1. **The index** gives every std file a fixed list of files it needs (`edges`), from every
   reference its declarations make, resolved in a scratch scope (`crates/elab/src/library.rs:278-328`).
   The list is "fixed per file, whatever else is loaded, so the check cache's keys and the
   load order can read `edges`" (`library.rs:343-347`).
2. **`arithmetic` counts as references to Omega.** The pre-pass that finds references treats
   an `arithmetic` expression as mentioning every name its proof will use, `Std.Omega.prove`
   and friends (`crates/elab/src/module.rs:4919-4922`, the list at
   `crates/elab/src/omega.rs:133-160`); `walk`, `byFacts` and `cases` do the same
   (`module.rs:4923-4949`). So `List/Toolkit.sw`'s edges included `Omega/Omega.sw`, whose
   own edges include `Int`.
3. **Loading follows the edges, whole.** A program's references name files; `load_needs`
   takes the closure over `edges` and loads it in dependency order (`library.rs:1354-1365`,
   `:1417-1444`, closure at `:389-403`). Each file is replayed from the check cache if it has
   an entry, else elaborated (`library.rs:1657-1700`).
4. **A replay needs every dependency the entry names, proofs or not.** An entry refers to
   outside declarations by path and interface hash, and replay first resolves *all* of them
   (`crates/elab/src/cache/mod.rs:4583-4600`) before reading anything, even in a load
   without proofs (the `proofs` flag is only used later). So even if Omega weren't loaded
   first, the entry would refuse to load without it.
5. **The proof sat inside a computing definition anyway.** `decreasing` compiles `f` to
   `f.%step`, whose body *is* the written body, with each recursive call's proof as an
   argument (`crates/elab/src/decreasing.rs:8-35`). `[decreasing := arithmetic …]` therefore
   put `Std.Omega.prove …` inside `List.replace.%step`'s body: part A of the entry (what
   importers read), not part B (the proofs, parallel-checking §10.4). `%irrel`,
   `%respects` and `unfold` are theorems and do go to part B.
6. **What `auto` may use follows the same edges.** A module's `library_reach` is the
   closure over `edges` of what it names (`library.rs:1373-1393`), and `auto` only uses
   library lemmas in that reach (`crates/elab/src/auto.rs:1400-1404`, `:1474-1478`); whether
   `auto` tries `arithmetic` is also the closure (`needs_reach_omega`, `library.rs:1399-1415`).
   So the old `List.replace` also widened what `auto` could use in every `List` program.

The kernel environment itself plays no part: it holds what was loaded, and nothing in it
asks for more. The kernel never reads a theorem's proof (rule F, `docs/core.md:145`; sealed
theorems), which is what makes the rest possible.

## 3. The design: load what the importer can see

### 3.1 What an importer can see, and what must stay true

A cached std file was checked by this build's kernel when its entry was written (exact
hits only, `cache/mod.rs:757-767`). An importer can use, of it:

- **statements** (types) of its theorems and definitions: always;
- **bodies** of its computing definitions: the checker may unfold them (`byComputing`,
  conversion), so they must be loaded;
- **proofs**: never. Rule F: a proof never computes while checking; rule I: any two proofs
  of one proposition are equal (`docs/core.md:145`). `axioms` and `audit` walk proofs, and
  already load them and refuse a stated theorem (`docs/core.md:230`).

What must stay true:

- **T1, trust (check-cache-trust.md).** Nothing is admitted that this build's kernel didn't
  check. A theorem replayed without its proof is a *stated theorem* (`docs/core.md:210-230`,
  D3732), made only from an exact entry. No new trust is added by this note beyond *who*
  loads without proofs (D3976).
- **T2, the cache never changes an answer.** What a program sees must not depend on whether
  a std file was replayed or elaborated, or on what else happened to load. Today that holds
  because "a program resolves and elaborates exactly as if every file were loaded"
  (`library.rs:6-7`), with `auto`'s reach as the deliberate exception, computed from the
  index only (§2 item 6). The design keeps the reach static (§3.3).
- **T3, hashes.** A definition's hash covers what its body mentions by interface hash
  (`crates/core/src/hash.rs:373-391`); a lifted proof (§3.2) is mentioned by its statement.
- **T4, the `%go`/`%step` shape.** `f`'s fuel and steps stay computing definitions with the
  same shape; only the proof *arguments* inside `f.%step` change form.

### 3.2 Proofs nested in definitions become sealed theorems

**The change.** When a computing definition's body contains a proof that isn't a bare
variable (a recursive call's `decreasing` argument, an `arithmetic` or `rewrite` passed as an
argument, a `[h := …]` given in a body), the elaborator lifts it to a theorem of its own,
`f.%step.%proof1 : (x: A) → … → m y < m x`, closed over the locals it uses, and the body
calls that theorem instead. Lean does exactly this (`abstractNestedProofs` makes `f._proof_1`
auxiliary theorems) **[recalled]**. The lifting machinery for `match` helpers already closes
a term over its locals (`lift.rs`, cited in interface-digest-cache.md C.1).

**Why it is sound and changes no answer.** The new term is a proof of the same proposition,
so by rule I it is equal to the old one everywhere the checker compares; by rule F no
checking ever computes into it; the theorem itself is checked by the kernel like any other.
The runtimes already skip proofs (`docs/core.md:230`, erased results), so programs run the
same. No kernel change.

**What it buys.** The definition's part-A record now mentions only the lifted theorem,
whose statement mentions `List.length`, `drop`, `<`; `Std.Omega.prove` moves to part B with
the theorem's proof. And a hash bonus: `List.replace`'s hash no longer covers how its steps
were proved, so rewriting a `decreasing` proof changes no user's hash (today SW-6109 changed
the hashes of `List.replace` and `NonEmptyList.replace`, `6ab15fbaa`).

**Cost.** More declarations (one per nested proof) and every definition with a nested proof
changes hash once (migration, doesn't count, D2303).

**As built (stage 1, SW-6146).** The elaborator drafts the lifted proof where it is written,
as it drafts a lifted `match` (`lift::lift_proof`, a `Draft` with `proof` set), and resolves
it with the body's other helpers, declared as a theorem named `owner.%proofN` (numbered by
source position under the same prefix as the `match`es: `f.%step.%proof1` in a `decreasing`
step, `twoMore.%proof1` in a plain definition). It is sealed as every theorem is (rule F; no
opaque flag), so the owner's term mentions it by its interface hash. Its parameters are what
the proof and its statement use, as for any helper, plus every variable and `let` in scope
whether used or not (`lift::proof_captures`: not the compiler's `%` variables, nor a plain `if`'s proof of its
condition, bound as `_`, which would make the `if` a decided one in `f.unfold` and the
equations (SW-6163), nor ones whose type or value mentions one of them or an unfinished definition), and its statement is the goal as written (a
tactic and a `[decreasing := …]` lemma give the same one). So the statement, and the owner's
hash, depend on the context and the goal only: rewriting the proof moves only the theorem's
own hash (`hash_stability::rewriting_a_lifted_proof_moves_only_its_theorem`). What is lifted, in the
body of a top-level definition whose result isn't erased, outside local definitions (whose
own theorems are sealed already):

- every proof `auto` finds for an `auto` parameter whose type is a proposition: a recursive
  call's `decreasing` argument, an index's bound (`xs.getLt 0`'s `0 < xs.length`), any other
  (`lift::auto_proof_arg`, at the places an `auto` argument is inserted, including on the way to a
  named argument, `two x y [q := …]`'s `p`; SW-6159, SW-6165);
- every argument given by name, `[h := …]`, whose parameter's type is a proposition, a tactic
  or a plain proof term (`[fits := Nat.leAddRight n 2]`, `[decreasing := …]`; SW-6159);
- every tactic expression whose goal is a proposition: `arithmetic`, `rewrite`, `cases`,
  `byFacts`, `algebra` and `walk` (not `byComputing`, whose term is `Refl` and mentions
  nothing).

A proof found or written inside a proof that is being lifted stays inside it, not a theorem of
its own: `Nat.gcd`'s `[decreasing := Nat.modLt a (Succ c)]` holds the `Succ c ≠ 0` that `auto`
finds for `Nat.modLt` (`lift::inside_proof`, a depth count on the declaration's state, SW-6165).
A proposition is told as the tactics' goals are, by the type's proof mark (`Ctx::mark_of_type`):
an argument whose parameter type isn't known to be one yet (it still holds an unsolved
metavariable, say) stays inline, and so does an `auto` argument whose statement mentions an open
goal (`apartFromFive ?` for `[auto ok: n ≠ 5]`): `auto` can't decide it until the goal is
assumed, so it waits with the body's other obligations as before (`lift::mentions_open_goal`,
SW-6169). Not lifted: a plain proof term passed positionally (`less (n + 2) n
(Nat.leAddRight n 2)`), and an implicit parameter's argument found by unification; §3.3 counts
their references as interface, which is only conservative. The SW-6159 example is
`examples/accept/lifted-proof-arguments.sw`.

A cost of capturing every variable (SW-7794, 23 Dec 2026): a `match` whose arm holds a lifted
proof calls its theorem, so the `match`'s helper takes every variable the theorem does, used
by the arms or not. Two calls of the helper that differ only in such a variable are then
different terms until the test is known, and a proof about the owner has to split the test
before both sides compute (`Http.Reader.lookHeadSought` does, three times;
docs/proving-guide.md, "Behaviours lanes rediscover"). In std it is 11 of 2,784 lifted
matches, which take 20 variables they wouldn't otherwise, 8 of the 11 in `Http/Wire.sw`
(`Http.Wire.no`'s `auto` bound on the status code). Capturing only what the proof and its
statement use would remove it, and bring back the review's F3: a proof that uses a variable
its statement and the arms don't would move the owner's hash.

One deviation from §3.2: a proof whose theorem can't be declared on its own stays where it
was written, the term it was before (`Elaborator::inline_proof`). That is when its statement,
what it captures or the proof itself mentions a definition not finished yet, most often the
owner: `less (f k + 1) (f k) arithmetic` in `f`'s own body, or a proof using a `let r := g k`
of `g`'s body, which the theorem would re-create. A theorem can't name an unfinished
definition, and putting it in the owner's group would put its proof back into the group's
hash. The same for a proof that captures a `decreasing` step's `%rec` (a statement about a
recursive call's result: the outer call's `[decreasing := …]` in Ackermann's `ack k (ack
(Succ k) j)`), since `%respects` and `%irrel` pass the step other `%rec`s, under which the
proof as written checks but a statement fixed to one `%rec` doesn't; and for one `auto` solved
with a bare variable. A generalised `match` whose motive is checked at lifting
(`check_motives_and_assume_goals`) may mention a lifted proof not declared yet (a recursive call in its
scrutinee), and so may an open goal's hypotheses: there each proof a motive or a goal mentions
stands for itself while the motives are checked and the goals assumed, taken back after (a
proof holding an open goal is left alone; a `match` in a proof a motive mentions is admitted
early, with the proofs in its arms, as any `match` of the body is). Since
whether a proof is lifted or inlined depends on what the proof mentions, rewriting a proof so
that it starts or stops mentioning the owner, a `%rec`, an unfinished definition or a plain `if`'s condition still moves
the owner's hash, as does using a variable `lift::proof_captures` leaves out. Stage 2's source rule still counts such a proof's references as proof-only, so stage 3
must treat them as it treats any part-A dependency outside the interface closure (the "needs
its full edges" flag).

### 3.3 Interface needs, from the source

**The change.** The index keeps `edges` (all references, for keys and for elaborating a file)
and adds `interface_edges`: the references that are *not* in proof position. Proof position
is decided from the source, so it is fixed per file as today's edges are:

- the body of a `theorem` (and of its local definitions);
- a `[decreasing := …]` argument, or any argument written `[name := …]` whose parameter is
  a proof (known from the callee's indexed signature where that is cheap; else counted as
  interface, which is only conservative);
- every tactic expression (`arithmetic`, `rewrite`, `cases`, `walk`, `byFacts`, `auto`,
  `byComputing`), wherever it is written: its result is always a proof.

Everything else counts as interface, which can only load more, never less.

**Who reads which.**

| reader | today | proposed |
|---|---|---|
| cache key of a file (`library_keys`, `cache/mod.rs:915-963`) | `edges` | `edges` (unchanged: an Omega change still re-checks Toolkit) |
| elaborating a file on a cache miss | closure of `edges` | the same |
| replaying a file (§3.4) | closure of `edges` | closure of `interface_edges` |
| a module's reach for `auto`, `needs_reach_omega` | closure of `edges` | closure of `interface_edges` |
| a namespace entry's list of library files and keys (`cache/mod.rs:1876`) | reach | closure of `edges` (conservative) |

The reach change is what keeps T2: hit or miss, Omega is outside a `List` program's reach,
so `auto` behaves the same even when a miss had to load Omega to elaborate Toolkit. It also
means `auto` in a `List` program never sees lemmas that only Toolkit's proofs used: today's
behaviour since SW-6109, and the right one (a file's proof tools aren't its importers'
vocabulary). A calling program that writes `arithmetic` itself names Omega directly, as now.

### 3.4 Replaying a std file without its proofs

**The change.** In a session that reads no proofs (a plain `check`, `Load::Diagnostics`; the
editor's diagnostics; the playground), a std file with an exact entry is loaded as follows:

1. its key from the index, as today (needs no loading);
2. load the closure of its `interface_edges`, each by these same steps;
3. replay its part A only, its theorems as stated theorems (the existing path,
   `set_load_without_proofs`, `cache/mod.rs:590-599`, `:670-672`).

For step 3 to work, the entry's dependency list must be split: part A's dependencies (in
the header, resolved before reading A) and part B's (resolved only by a whole load). Today
the list is one, resolved entirely (`cache/mod.rs:4583-4600`). The encoder records whether
part A's dependencies all lie in the interface closure; if not (an `interface_edges` rule
missed a case), the entry says "needs its full edges" and the loader takes step 2 over
`edges`: slower, never wrong. A test asserts no std file needs that.

Sessions that read proofs (`Load::Everything`: `axioms`, `audit`, tests' reliance, `--recheck`)
load whole entries and full edges, as today (`crates/driver/src/project.rs:340-351`). A
session never mixes the two for one file (parallel-checking §10.4's rule).

### 3.5 Designs compared

| design | what an importer of `List` loads warm | cold | kernel change | trust change | verdict |
|---|---|---|---|---|---|
| **A. Status quo + rule** ("no heavy tactics early in std", SW-6109) | List only, if authors obey | List only | none | none | works, but taxes authors and is enforced by benchmark surprises |
| **B. This note**: lift nested proofs, interface edges, replay without proofs | List, plus only what List's statements and bodies mention | List + Omega + Int, once per fill | none | stated theorems in plain checks of std (D3976) | **recommended** |
| **C. A proof stub term**: replace proof subterms with an "elided proof of T" node at load time, no lifting | as B | as B | **yes**: a new term form the kernel must accept | the stub is a trusted term | worse: same gain, a kernel change and a new trusted form |
| **D. Split every std file into interface and implementation files** by hand (Lean's `module` system has public/private parts **[recalled]**) | as B, file by file | as B | none | none | heavy for authors; B gets it per declaration automatically |
| **E. Lazy loading per declaration** (load a declaration's record when first named) | less than B | as B | id assignment by load order changes | none | large change to ids, replay and the cache; files are small enough that B's file granularity loses little |

B is A's benefit without A's rule, using machinery that already exists (stated theorems,
parts A/B, the lifter). Its costs: one more index pass, a split dependency list in the entry
format (`FORMAT` bump), hash churn from lifting, and one more mode a plain check runs in.
It rules out nothing later: E could still be layered on top.

## 4. Cold starts: what exists, what is proposed, what is open

Cold is where the cost is felt (the table in §1), so B alone isn't the whole answer.

**Exists today [read]:**

- **Per-file keys.** A std file's key covers its text and its needs' keys
  (`cache/mod.rs:915-963`), so editing `Toolkit.sw` re-checks Toolkit and what needs it,
  not Omega. Invalidation is already per file *for the key*.
- **But the stamp is whole-std.** An exact hit also needs the entry's stamp to match the
  library's whole index of names (`cache/mod.rs:757-767`, `library_interface_of` at
  `:2757-2781`, every name of every file). So a std commit that *adds a name anywhere*
  (adding `List.replace` did) makes every std entry miss, and so does any compiler rebuild
  (the build fingerprint). cold-std-check §2.3 counted about 40 such cold-std events a day
  on `main` **[git, that note]**; §9 there left the name index open as "a trust question of
  its own (a new name can make a short name ambiguous elsewhere)".
- **Shipped std caches.** The installed CLI reads `share/stitchwort/std.cache` (cold-std-check
  stage 4, SW-2163, built); the playground ships its std cache (`web/bundle-std-cache.mjs`)
  and replays it, so a visitor's std is warm. The editor keeps a cache per project
  (`crates/lsp/src/source.rs:50-61`): warm after its first fill, cold after each rebuild of
  a checkout build.
- **Carry-over** across builds with the same kernel side (check-cache-across-updates.md),
  on in the editor (`crates/lsp/src/source.rs:67-69`), opt-in in the CLI.

**Proposed here:** B, which makes a warm import cheaper but leaves a cold fill as it is.

**Open, and worth its own note (D3978):** narrowing the stamp's name index to the names a
file's elaboration can actually see (its imports' namespaces, its own, the dot-call targets
it can reach). Then adding a name to `List/Toolkit.sw` would miss only the files that can see
`List` names, not `Float/Theory.sw`. This is the lever for Matt's own loop, where std
changes many times a day; I estimate it removes most of the "added a name" cold fills
**[estimated; how many of the ~99 weekly std commits add names isn't counted]**, not the
compiler-rebuild ones. Its risk is exactly T2 (ambiguity and suggestions read the whole
table), so it needs a Fable or Opus paper first, not a build.

**Not proposed:** shipping a pre-elaborated std for checkout builds. The entries are
build-stamped; on a checkout every rebuild is a new build, and carry-over is the existing
answer there.

## 5. What the `check-closed` benchmarks should measure

**Today.** Each `check-closed-*` program starts from `Session::for_stack` with no cache and
counts `session.load` of `import Std (List, Nat)` plus a closed `cost` and one line
(`crates/bench/src/programs.rs:288-336`, `closed` at `:340-342`, `check` at `:452-461`)
**[read]**. So each counts *elaborating List and Nat from source* plus the line it is about
(whether the checker avoids computing `cost`). A heavier proof in `List/Toolkit.sw`, or a
new edge, moves every one of them, and a +345% jump looks like a checker regression.

**Proposed (orchestrator's call, listed in §7):**

- `check-closed-*` prepare a session that has loaded the same imports (a first
  `session.load` of the imports alone, in the set-up), and count only the program's own load.
  Then they measure what they are named for, and a jump means the checker computed something.
- Add **`load-list-cold`**: `import Std (List, Nat)` and one line, from source, as today's
  benchmark does by accident. It is the honest proxy for "a std file got heavier to check"
  and for what a `--no-cache` or first-fill user waits.
- Add **`load-list-warm`**: the same, replayed from a `MemoryStore` filled in the set-up
  (`crates/driver/src/check_cache.rs:357`). This is what users feel day to day, and the one
  design B shrinks.

## 6. The rule and the guard

**"Avoid `arithmetic` in early std files" becomes unnecessary** after stages 1 to 3 for the
warm import and for `auto`'s reach, with two exceptions that remain true:

- **Cold fills still pay.** Checking Toolkit from source elaborates Omega and Int first. A
  cold fill of all std pays that anyway; a cold fill for a `List`-only program (first run
  after a change, `--no-cache`, `load-list-cold`) pays it extra, about the difference
  Measurement 2 gives.
- **Cycles.** A file that Omega or Int needs can't use `arithmetic`: its edges would make a
  cycle, an internal error (`library.rs:26-27`). That is a layering rule, unrelated to cost,
  and stays. (Omega uses only `List.append` and `List.length`, `crates/elab/src/std/Omega/`,
  so `Toolkit.sw` isn't below it **[read, grep]**.)

**SW-6114's guard still makes sense, reworded.** Before stage 3 it guards today's rule: a
program importing only `Std (List, Nat)` loads no `std/Int` or `std/Omega` file. After stage
3 it should guard the design's promise instead: *warm* (from a filled `MemoryStore`), that
program replays no `Int` or `Omega` file; and a second assertion that no std entry is marked
"needs its full edges" (§3.4). The cold form would then be a cost budget, which
`load-list-cold` tracks better than a pass/fail test.

## 7. Calls I made

- Lift every nested proof that isn't a bare variable, rather than only those that would add
  an edge: a rule that depends on what is loaded would break T2.
- Proof position is decided from the source (§3.3), conservative where unsure, so edges stay
  fixed per file; the entry's "needs full edges" flag is the safety net, not a second source
  of truth.
- Cache keys keep full `edges`: a change to Omega still re-checks Toolkit (its proof might now
  fail). Interface-digest stage B could later relax that; not here.
- `auto`'s reach and `needs_reach_omega` follow `interface_edges`.
- Sessions that read proofs keep loading everything; only sessions that read no proofs use
  §3.4.
- The benchmark split in §5 is a measurement change, not Matt's.
- Order (§10): lifting (stage 1) is useful alone (hash stability); interface edges and
  replay without proofs (stages 2, 3) gain nothing for `decreasing` without it, so stage 3
  lands after both.

## 8. Decisions for Matt

**D3976: Should a plain check (and the editor's diagnostics) load cached std files without
their proofs, so importing a std file never costs what its proofs used?**
*The problem:* a std author who proves something with a heavy tactic makes every program that
imports the file load the tactic's library. *The change:* sessions that only report
diagnostics replay std entries as statements plus computing bodies (stated theorems, as
`check --jobs`'s workers already do since D3732), loading only what those mention;
`axioms`, `audit`, tests' reliance and `--recheck` keep loading everything. *What it should
do:* a warm `List` program loads no `Int`/`Omega` even when `List`'s proofs use
`arithmetic`; authors stop avoiding tactics. **[rec: yes**: the stated theorem is only made
from entries this build's kernel checked, so no unchecked proof is used; only less is
loaded. It extends an existing trust decision to a new kind of session, which is why it is
yours.**]**

**D3977: Should a proof written inside a definition (a `decreasing` argument, an `arithmetic`
passed to a function) become a hidden theorem of its own?**
*The problem:* such proofs sit inside the definition's body, so its importers need everything
the proof used, and the definition's hash changes whenever the proof is rewritten. *The
change:* the compiler moves each into a sealed theorem named after the definition (Lean does
the same); the program means and runs exactly as before. *What it should do:* `List.replace`
with `[decreasing := arithmetic …]` adds nothing to an importer's load; editing such a proof
no longer changes the definition's hash or re-checks its users. Hashes of definitions with
nested proofs change once. **[rec: yes**: no kernel change, and it is what makes D3976 cover
`decreasing`.**]**

**D3978: Commission a paper lane on narrowing the library-wide name index in every std
entry's stamp, so adding a std name re-checks only the files that can see it?**
**[rec: yes**: it is the biggest remaining cold-start cost in the daily loop (§4), but it
touches T2 (name ambiguity), so it is a design question before any build.**]**

## 9. Measurements to run

For the orchestrator, release CLI, from a project folder with `import Std (List, Nat)`
programs (`STITCHWORT_JOBS=2`):

1. **Warm replay cost of Int + Omega today.** `stitchwort check --timings=all P1.sw` and
   `P2.sw`, each run twice (keep the second): P1 is the `[1,2,3].length` program, P2 adds
   `theorem t (a b: Nat) (h: a < b): a + 1 <= b := arithmetic`. Report the `std/Int/*` and
   `std/Omega/*` "(cached)" rows' ms and the two wall times and peak RSS (`/usr/bin/time -l`).
   This is the most design B can save warm.
2. **Cold cost of Int + Omega.** The same with `--no-cache`; the sum of the `std/Int/*` and
   `std/Omega/*` rows. This is what the rule in §6 still costs a cold List-only fill.
3. **Load without proofs on std, as it stands.** P1 and P2 warm with
   `STITCHWORT_LOAD_PROOFS=0` (`crates/cli/src/main.rs:3284-3291`), against item 1: the part-B
   saving for std alone, before any of this note is built.
4. **How often the name index colds std.** Over the last week of `main`, the commits that
   change `crates/elab/src/std/**/*.sw` *and* change `library_interface_of`'s inputs (a name
   added, removed or re-kinded): a `git log` script comparing each commit's declared names,
   or simpler, the count of commits whose std diff adds a line starting `def `, `theorem `,
   `type ` or `instance `. Sizes D3978.

### Results (orchestrator, 5 Dec 2026, release CLI at 8cee059d7, `STITCHWORT_JOBS=2`, measured)

| | P1 (`[1,2,3].length`) | P2 (adds an `arithmetic` theorem) |
|---|---|---|
| 1. warm wall, peak RSS | 0.06 s, 58 MB | 0.05 s, 53 MB |
| 1. warm `std/Int`+`std/Omega` rows | 5 rows, 11.4 ms | 4 rows, 11.1 ms |
| 2. `--no-cache` wall, peak RSS | 1.12 s, 163 MB | 0.87 s, 169 MB |
| 2. `--no-cache` `std/Int`+`std/Omega` rows | 400.9 ms | 402.8 ms |
| 3. warm, `STITCHWORT_LOAD_PROOFS=0` | 0.06 s, 58 MB | 0.05 s, 52 MB |

4. Last 7 days of `main`: 159 non-merge commits touched std; 126 of them add a line starting
`def`, `theorem`, `type`, `instance` or `lemma`, so by §8 they'd make every std entry miss
(about 18 a day).

Reading: P1 still loads Int and Omega after SW-6109, via other List files (`List/Count.sw`,
`List/Append.sw` use `arithmetic`). Warm, they cost about 11 ms of a 60 ms run; cold, about
400 ms of 1.1 s. `STITCHWORT_LOAD_PROOFS=0` saves nothing measurable on these small programs.
So the warm saving from stages 1-3 is small for small programs, and cold fills, frequent here
(item 4), are where the time goes: D3978 is the larger win.

## 10. Tickets to file

Stages, in order:

0. **Measurements 1 to 4** (orchestrator, 15 min).
1. **Proofs nested in definitions become sealed theorems** (D3977). Opus (generates kernel
   terms; Opus review per D2364), 90 min. Lift in the elaborator after a computing body is
   checked; start with `decreasing` arguments and tactic expressions. Tests: the `decreasing`
   examples (`examples::accepted_examples_check` filtered to `decreasing`), a new example where
   a lifted proof is used by `byComputing` on the definition, `examples::soundness` (all of it,
   per the soundness-set rule for term changes), hash_stability prelude/examples/projects
   re-recorded.
2. **`interface_edges` in the index; reach follows them.** Opus (T2, `auto`), 60 min. Tests:
   a new library-index unit test (a std-shaped file whose proof uses `arithmetic` has Omega in
   `edges`, not in `interface_edges`), an `auto` test that a program importing such a file
   doesn't use the proof-only file's lemmas, the existing `auto` reach tests (SW-1354's).
3. **Split entry dependencies; replay std without proofs in diagnostics sessions** (D3976).
   Opus (trust boundary), 90 min. `FORMAT` bump; header lists part A's dependencies; the
   "needs full edges" flag. Tests: `check_cache` tests for (a) a warm List-only program
   replays no file outside the interface closure, (b) byte-identical diagnostics with and
   without, (c) an `axioms` run after a diagnostics run loads whole entries, (d) no std entry
   needs full edges (a one-file probe per std file is a std-wide audit: leave the sweep to the
   verifier).
4. **Benchmarks and guard.** Sonnet, 45 min. §5's split (`check-closed-*` over a preloaded
   session; `load-list-cold`; `load-list-warm`) and SW-6114 reworded as in §6. Absorbs
   SW-6114. Tests: run the three changed benchmarks once each with a low iteration count;
   the guard test by name.
5. **Paper: a narrower name index in the stamp** (only if D3978 is yes). Fable, 45 min.

Stages 1 and 2 are independent; 3 needs both; 4's benchmark half can go first.

## 11. What this note doesn't cover

- Interface-digest stage B for library files (keys by digest rather than by text), which
  would stop an Omega *proof* edit from re-checking Toolkit: interface-digest-cache.md §1.5.
- The core's own cost per session (core-cache.md).
- Whether the editor's `+nav` modes should load std without proofs: hovers into std read
  statements, but go-to-definition into a proof would then need a whole load; left to stage
  3's lane to check against `crates/lsp`.
- I couldn't time anything; every gain above is estimated except the orchestrator's table.
