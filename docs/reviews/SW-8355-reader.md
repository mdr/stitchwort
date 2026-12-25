# A fresh reader's report on memberships as conditions (SW-8355)

WIP, first push. Read: `f6337ea057` against its merge base `12e6805d71`.

**Verdict so far: don't merge as it is.** Nothing false was accepted. But the
review page says one odd proof is refused, and I found five kinds, one of them a
plain bug, and three kinds of proof that get hundreds to thousands of times slower.

Every program named below was run with both binaries. The files are in
`SW-8355-reader/`; those numbered 1 to 5 pass before and are refused now.

1. **Equations and `match induct` disappear** for a function with a guard on a
   list behind a name: `| [k, ..rest] if k ∈ vowels => …`. File 1.
2. **`cases` under `if k ∈ 0 ..< 24`** takes 0.3 to 18 s, was 2 to 4 ms. File 2.
3. **A list's proof `if n ∈ s then byFacts else cases`** is refused. File 3.
4. **The hypothesis of a guarded arm's equation** on a list is another
   proposition. File 4.
5. **`rewrite` between `if n ∈ s` and `if s.contains n`** fails, sets too. File 5.
6. **A recursive function that asks its own result** doubles its steps at each
   level of recursion in a proof by computing. File 6.
7. **`auto` inside bracketed `&&`s** doubles the check at each level. File 7.
