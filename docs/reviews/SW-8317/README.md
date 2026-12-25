# SW-8317: the slow refusal, from a fresh checkout

`cure.patch.txt` is the trial of the cure. It applies to the standard library of
commit `ba185c06ec` (batch 58), which this branch had at `2cc84ec166`. With it a proof
that names the way of a second read wrongly is refused, but only after minutes.

From the root of a checkout, with `BIN` the release binary built from that commit
and `T` a folder that doesn't exist yet:

```sh
mkdir "$T" "$T/tree"
git archive ba185c06ec crates/elab/src/std examples/accept/sql-keeps.sw | tar -x -C "$T/tree"
mv "$T/tree/crates/elab/src/std" "$T/std"
cp "$T/tree/examples/accept/sql-keeps.sw" "$T/"
git show 2cc84ec166:docs/reviews/SW-8317/cure.patch.txt | patch -p1 -d "$T/std"
sed '119s/means way now/means way.asked now/' "$T/sql-keeps.sw" > "$T/edited.sw"
cd "$T"
"$BIN" check --std-dir "$T/std" --cache-dir "$T/cache" --timings edited.sw      # quick, once the library is in the cache
"$BIN" check --std-dir "$T/std" --cache-dir "$T/cache" --timings sql-keeps.sw   # the slow one
```

The first check also checks the library, 2 to 4 minutes, and keeps it in
`$T/cache`. Then:

- `edited.sw` is accepted: `billedKeeps` takes 7,090,919 steps, 4 seconds.
- `sql-keeps.sw` is refused after 690 million steps, 407 seconds here with other
  work on the machine: `E-TYPE-MISMATCH` at 120:29, the `kept` of `| None => kept`,
  "expected: (Std.Effect.runPure (handle …) …).Keeps Shop.Charged …, found:
  now.Charged". On the way it notes "still checking `Main.billedKeeps`: over
  250,000,000 evaluation steps so far, unfolding a function the compiler made for
  `billed`", and at 500 million "re-checking after an error at 120:29".

The two files differ in one word: the second read of the program is answered
`way.asked`, and the unedited proof matches on what `way` answers. So the
`match` finds nothing in the goal to replace, and the goal stays stuck.

`orders.sh.txt` is something else: the false theorems on PostgreSQL. Its first lines
say how to run it.
