# Library lemmas

Part of the [proving guide](../proving-guide.md): checking, auditing, testing and naming them.

## Checking, auditing and testing a std lemma

Std is a folder of files (`crates/elab/src/std`), not a project, so the
commands that name a project's namespaces take a different form
([testing.md](../testing.md#editing-the-standard-library), SW-2863). The
checkout's library is found from the binary, so they run from any folder;
`--std-dir DIR` names another copy.

- **Check the file** a lemma is in, with its path relative to the library:
  `stitchwort check --std Float/Theory.sw` (or `Std.Float.Theory`, or a
  folder, `Float`). It checks that file in full, proof bodies included, and
  the files it needs:

  ```
  checked 1 standard library file
  ```

  The cache is `.stitchwort/cache` in the current folder, as for `check`.

- **Audit a lemma by its full name**, from any folder, including a project's:
  `stitchwort audit Std.Float.Theory.absBelowOf`. With no findings it prints
  the summary alone ([rules.md](rules.md), rule 3, asks for that line in the report); `--verbose`
  adds a line per theorem, with its axioms and search result:

  ```
  audited 1 theorem: 0 failed, 0 with warnings, 1 passed
  ```

  Only the files that the lemma needs are read, so this takes seconds. Give
  several names as several arguments. One that the library doesn't have is an
  error.

- **Run its tests** with `stitchwort test --std Float/Theory.sw` (or a
  folder, or `Std.Float.Theory`). `check --std` checks a test's body but
  doesn't run it. `--only NAME` runs one test. The results aren't cached, and
  the usual evaluator is slow: add `--machine` or `--native` for tests that
  take long
  ([testing.md](../testing.md#editing-the-standard-library)).

- **Try a test before it is in the library** by putting it in a
  scratch `.sw` file with an import of what it uses, and run
  `stitchwort test FILE`:

  ```
  import Std (Float, Int, Nat)

  test "abs" := Float.abs (-2.0) == 2.0
  ```

  ```
    ✓ abs  ran
  1 test(s): 1 passed, 0 failed (0 from the cache)
  ```

  `--only NAME` runs one test of the file. Tests are runtime checks of
  closed `Bool` expressions, not proofs.

## Before you add or change something

- **A new file needs no registration.** Every `.sw` file in the library's
  folder is read. Only a new file in `core/` needs a line, in
  `core/order.txt`.
- **A loose file can't declare a name in the library's namespaces.**
  `theorem Nat.foo` there is `E-STD-NAMESPACE`, and so is `namespace
  Std.Nat`. Try the law under a name of your own (`fooLaw`), and give it its
  full name when you move it into the library. Or copy the library's folder,
  put the law in a new file there, and run `stitchwort check --std --std-dir
  COPY Nat/Foo.sw`.
- **The doc examples of one file share a namespace.** Two examples that both
  define `shown` clash (`E-DUPLICATE`). `check --std` doesn't look at doc
  examples: run `stitchwort dev examples Nat/Foo.sw`.
- **Editing a definition that has a native switches the native off.** Such a
  definition has the line `-- Has a native, pinned by hash` above it, and an
  edit to anything it uses counts too. Programs then run the definition as it
  is written, perhaps a hundred times slower, or for a few types don't run at
  all. The commands that load the definition warn, "native code is off for
  changed library definitions". Follow [natives.md](../natives.md), and run
  `pinned_hashes::` (`stitchwort-driver`, binary `library`).
- **A definition proved equal to the old one can still cost more steps**, and
  a proof elsewhere can then run out. After changing how a definition
  computes, check the apps of the trials, all or by a part of their names:
  `task check:trials` or `task check:trials -- ninth library-loans`.

## Names that end in `Cong`

A std lemma whose name ends in `Cong` is checked as a congruence lemma for
the function named by the rest of it: the test
`pinned_hashes::every_std_congruence_lemma_passes_validate_cong` in
`crates/driver/tests` strips the suffix and requires a function of that name
(or one of the five listed exceptions there); unless that function takes no
function parameter, it runs `validate_cong` (`crates/elab/src/congruence.rs`)
on the statement. That statement must take the function's parameters in
order, with each function parameter twice consecutively, then one premise
`(x…) → f1 x… = f2 x…` for each such parameter (the premises come after all
the parameters), and conclude `F … f1 … = F … f2 …` with the other
arguments the same:

```stitchwort
theorem List.mapCong ∀ (xs: List a) (f1 f2: a → b)
    (ef: ∀ (x: a) => f1 x = f2 x):
    List.map xs f1 = List.map xs f2
```

A lemma that isn't a congruence lemma for the function its name would name
must not end in `Cong`: name it otherwise, as `List.consEqOfEq` is (e.g.
`...EqOfEq`).
