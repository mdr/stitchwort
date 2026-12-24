# SW-8038, rule A: handover (24 December 2026)

For an agent starting without the earlier context. The design is
`docs/proposals/abstract-values-worked-out.md` (on `lane/SW-8038`, head `f478a8568b`,
and going into main): outside an abstract type's home, a declaration whose statement
shows the type's constructor or a field can't be named (rule A), and the unifier
won't solve an unknown with a hidden value (rule C, not this lane's). **Rule A is not
to be merged before Matt answers D4212** (may a proof outside the home use such a
lemma; the paper recommends no).

This branch, `lane/SW-8038-source`, from main `e0ad09c5bc`, holds rule A as built for
its first, counting build. The work stopped there for a machine switch-over.

**Since finished on this branch (the same day):** the count found nothing outside this
ticket's own probes, the counting switch (`STITCHWORT_ABSTRACT_SHOWN_COUNT`, `count_shown`)
is out, so the script and the runs below can't be repeated on a later build, and what the
checker finds without its being named is covered too. The rest describes the counting build.

## What is done

Three files, 222 lines added.

- `crates/elab/src/abstract_types.rs`
  - `Use::Shown(name, Stated)` and `enum Stated { Lemma, Value, Constructor }`: the
    new use, and the kind of declaration, decided by `Def::proof()` and by whether a
    constructor is named, never by a name.
  - `Elaborator::shown_by(types)`: the abstract types whose representation the
    given types show: a `Term::Ctor`, `Term::Proj` or `Term::Case` of an abstract
    type, or a `Term::Def` that is a record accessor of one, found in
    `tables.records[d].projections`.
  - `Elaborator::abstract_shown(id)`: `shown_by` a definition's type, memoised in
    `caches.abstract_shown` once the definition is final. It notes the read
    (`reads::note_row`) before the memo and works with reads paused, as
    `auto::result_head` does, so a read list doesn't depend on the memo.
  - `Elaborator::shown_outside(global)`: for a `Global::Def` (its type) or a
    `Global::Ctor` (its field types and result indices), the abstract type shown
    whose home the declaration being elaborated is outside, with the `Stated` kind.
  - `Elaborator::count_shown`: the counting line (below).
  - `check_abstract_def` (names found by dot notation, called from `dot.rs`) refuses
    what `shown_outside` finds; `abstract_error` has the message and a note with the
    remedy for each kind.
- `crates/elab/src/scope.rs`: `abstract_global` (the one place `resolve` asks whether
  a name is hidden) calls `shown_outside` for constructors and definitions;
  `abstract_use_named` puts the written name into the error at the two places that
  report it.
- `crates/elab/src/state/caches.rs`: the memo `abstract_shown`, emptied in `clear`
  and cut in `forget_from`.

**What the build does.** With `STITCHWORT_ABSTRACT_SHOWN_COUNT=1` it refuses nothing
and prints a line per use. **Without the variable the rule is on and refuses**: the
commit message's "refuses nothing" holds only with the variable set. The variable is
read in `shown_outside`, is not in the table in `docs/testing.md`, and is to be
removed before the final build.

**Run on this build** (one release build, 14 minutes; `cargo fmt` was run after it,
formatting only):

- The reject probe (`SW-8038-rule-a/reject-*.sw.txt`), with the variable: checks,
  and prints lines for all ten routes, the record, the field read and the proof.
  Without it: 15 `E-ABSTRACT` errors, one for each definition in `out`, with
  messages such as "`Pass` is abstract: `Pass.shown` states its representation, so
  it can't be used outside `Home`".
- The accept probe (`accept-*.sw.txt`), with the variable: checks, no line.

Nothing else was run: no test, no clippy, no count over std or the examples.

## What is left of the brief, point by point

1. **The count, before anything else.** Not run beyond the two probes. Over std, the
   examples, aoc, games/rogue and tools/fmt; if anything in the repo would be
   refused, send the list and wait. The earlier estimate, by grep, is that nothing
   is: ten theorems in `BiMap` read a hidden field and none is named outside
   `BiMap.sw`.
2. **Remove the counting switch**, then the final build.
3. **`auto`, lemma searches, `cases` and `rewrite` hints**: a flagged lemma they
   find by themselves is to be skipped outside the home, not an error; and no
   message is to suggest one by name. Not probed. What was read: `auto` finds only
   instances by itself (`auto.rs`, the test before `auto_eligible_from`); `search`
   is the CLI's and checking never uses it (`search.rs`, module comment), but it
   would list flagged lemmas; `abstract_types.rs` `lemmas_about` lists the home's
   lemmas about a sealed function in `E-REFL`'s notes, and needs the filter
   (`abstract_shown(id).is_empty()`); `congruence::candidates` finds `rewrite`'s
   congruence lemmas beside a function by suffix, unread beyond that.
4. **A lemma that shows the representation only after computing its statement**
   (`def Shows: Prop := Pass.use Token 0 = …` in the home, `theorem h: Shows`).
   Not run. Expected: A doesn't flag `h` (its type is a call), and that is no hole
   for a `def`, since the home's definitions are sealed outside and the unifier
   can't unfold `Shows`. Through an instance's member it would unfold: that is the
   paper's source 2, rule C's.
5. **Examples.** Copy the two probes in as
   `examples/projects/reject/abstract-type-statement-shown` and
   `examples/projects/accept/abstract-type-statement-functions`, each with a
   `stitchwort.yaml` (the reject one begins `# expect-error: E-ABSTRACT`), and
   record them: `task test:example NAME=… UPDATE=1`. The reject probe's last
   definition, `inProof`, is D4212's case: keep or move it as Matt answers.
6. **Docs.** `docs/codes/E-ABSTRACT.md` and `docs/syntax.md`, "Abstract types", the
   bullet "Hidden outside the home": the paper's §7 paragraph. `docs/core.md` only
   if what the kernel is told changes; it doesn't.
7. **Tests on the final build**, one command at a time: the two projects; the six
   abstract examples in check mode (`task test:example
   NAME=abstract-type,abstract-bag,bag,bimap,deceq-by-key,new-type-auto-bound`);
   `scan_tests::` and `undo::tests::` (`cargo nextest run --release -p
   stitchwort-elab --lib -E 'package(stitchwort-elab) & (test(/scan_tests::/) |
   test(/undo::tests::/))'`: required, since the memo is cut on a rewind);
   `task snap:hashes PRELUDE=1` in check mode; `check --std` and `test --std` on
   `Bag/Bag.sw` and `BiMap/BiMap.sw`; clippy on elab; `task snap:hashes
   NAME=abstract-type-statement-functions` once, last, alone.

## Building and running the count

`nice -n 15 nix develop -c task build` in the worktree; the binary is
`target/x86_64-unknown-linux-musl/release/stitchwort`. A copy of this commit's build
is `…/scratchpad/SW-8038/count-A` while that folder lasts.

Set `STITCHWORT_ABSTRACT_SHOWN_COUNT=1` and `STITCHWORT_JOBS=2`, with a fresh
`--cache-dir`: a declaration the cache answers for is not elaborated and prints
nothing. Lines go to standard error.

- std: `stitchwort check --std --std-dir crates/elab/src/std --cache-dir DIR FILE`
  for each library file that mentions an abstract type or a user of one;
- an example: `stitchwort check --cache-dir DIR examples/accept/NAME.sw`; a project:
  `stitchwort check --cache-dir DIR` in its folder;
- aoc, games/rogue, tools/fmt: `stitchwort check --cache-dir DIR` in each folder.
  These whole-project checks are the orchestrator's to run, not a lane's.

`SW-8038-rule-a/count-A.sh.txt` is the script for std and the examples (worktree,
scratch folder, `std` or `examples`); it expects the binary at `count-A` in the
scratch folder.

A line: `abstract-shown: Home.Pass.shown (Lemma, shows Home.Pass) used in
Out.viaPair: program`. The parts are the declaration named, its kind, the abstract
type, the declaration naming it, and `statement`, `proof` or `program`. Read it
with these in mind:

- one use prints several lines, since a name is resolved several times: count with
  `sort | uniq`;
- some repeats give the user as `Out.(a test or an expression)`, from a pass with no
  declaration set: the same uses again, not more of them;
- `proof` means the declaration's result is erased (a theorem, a proposition); a
  proof passed as an argument inside a `def` prints `program`;
- no file or line: the declaration's full name is there instead.

## Probes and binaries

In `…/scratchpad/SW-8038/` (may not survive; the sources that matter are copied
into `docs/reviews/SW-8038-rule-a/`):

- `count-A`: this commit's build. `before`: main before any fix. `after3`: the body
  walk of `lane/SW-8038` at `a494b1631f`.
- `exA/reject/…`, `exA/accept/…`: the two example projects (`reject-*.sw.txt`,
  `accept-*.sw.txt` here).
- `routes/`, `reads/`, `index/`, `unread/`: the earlier lane's probe projects.
- `computed/`: the instance probes, the `Vault` one among them
  (`vault-home.sw.txt`, `vault-out.sw.txt` here).

A `.sw` comment is `--`; a `stitchwort.yaml` comment is `#`.
`STITCHWORT_DUMP_KERNEL` needs the full name (`Out.viaPair`) and a fresh
`--cache-dir`, or prints nothing.

## Rule C, for whoever builds it

- **The leak it closes.** `vault-home.sw.txt` and `vault-out.sw.txt`: no statement
  shows anything, two instances of the home compute to records, and `inside
  byComputing` gets the vault's key. It checks on `before` and on `count-A`; rule A
  doesn't see it.
- **Where an unknown is solved.** `crates/elab/src/unify/solve.rs`, `solve`: `?m
  spine = rhs`, the solution written by `rename`, which calls `rename_in`.
- **Where a term the author couldn't write is already refused.** The same `rename`:
  it "fails if `value` mentions `m` itself … or a variable the renaming doesn't
  cover" (`Fail::No`), and then the unknown stays unsolved. A glued call is written
  as the call, and unfolded only when its arguments can't be written.
- **What to build.** In `rename_in`, at `Value::Ctor` and at a projection, fail when
  the data type is abstract and the namespace being checked is outside its home.
  The unifier doesn't know that namespace today: it has to be handed in.
  `abstract_types::under(key, home)` is the test and `tables.abstract_homes_all()`
  the table. A plain failure gives "can't work out `pass`"; the error wanted is
  `E-ABSTRACT`, saying the only value that fits is hidden, so the failure needs a
  reason the caller can report. Check that a call written folded
  (`Sized.size tally`, `Entry.entry`) is still accepted: both are in
  `computed/src/voting.sw` in the scratch folder.
- **What it will meet.** With A in place no visible type shows a representation, so
  C should fire only on computed terms. Without A it refuses `aTag.n` for
  `aTag: Tagged Token`. It also refuses inside proofs, since the unifier doesn't
  know what an unknown is for: that is the paper's second question for Matt.

## Warnings

- The rule is on in this commit without the variable. Don't merge it.
- A never refuses at the declaration: the home's own lemmas stated with fields are
  normal (`BiMap` has ten). The error is where one is named outside.
- A constructor of an ordinary type of the home's, stated with a hidden constructor
  (`Held: Holds Token`), is hidden outside under A, in patterns too. The earlier
  lane's accept example matched on one; under A that is refused by design.
- `shown_by` does not see the shared field accessors of an abstract data type that
  isn't a record: `abstract_field` knows those only by path, and a table of what a
  type's declaration generated doesn't exist (the paper, §5).
- Whether an `import Home (aTag)` of a flagged name is itself refused was not
  tried; the reject probe names it as `Home.aTag`.
- Builds here take 14 minutes; check `/proc/loadavg` (5-minute figure under 15) and
  `free -m` (5,000 MB available) first.
