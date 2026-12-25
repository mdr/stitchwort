# A law about a write, with the changes left out (SW-8337)

`Sql.Table.setKeyed .id (Sql.is id) done` is refused for a `set` whose changes are all known, such as `[Sql.to .done True]`, unless `[changes := …]` is given. [forms.sw.txt](forms.sw.txt) has the forms tried; copy it to a `.sw` file to check it. On batch 59's library, with batch 58's compiler:

| Form | |
|---|---|
| `named`: a hypothesis about `(markDone id).apply shop`, the guide's | refused at `saved` |
| `inPlace`: the same with `Jobs.table.set […] …` written out | refused at `saved` |
| `otherLaw`: `Jobs.table.setSaved shop after _ _ saved` | refused at `saved` |
| `asEquation`, `asEquationComputed`: a law with the write an unknown of its own, and `write = table.set changes of check` beside it | refused at `saved` |
| `changesGiven`: `named` with `[changes := …]` | accepted |
| `unknownValue`: a change whose value isn't known, `job.quoted + by` | accepted |

The first three say this (the third calls `_changes` `` `Sql.Table.setSaved`'s `_` for `changes` ``):

```
[E-TYPE-MISMATCH] Error: type mismatch
 expected: (match Sql.Table.setRefusal Jobs.table _changes with …) = Ok after
    found: (match Sql.Table.setRefusal Jobs.table [Sql.to (.done) True] with …) = Ok after
 `_changes` is `Sql.Table.setKeyed`'s implicit `changes`, not worked out; give it with `[changes := …]`
 they first differ at `(match (match _changes.find (change => (List.decEq Std.Char.decEq … …).holds) with …) with …)`
   against `(match if ({ fields = … }.kept (List.map … …)).not then Some { fields = […] } else None with …)`
```

The two with an equation say `expected: _write.apply _state = Ok after`, with neither `_write` nor `_state` worked out.

**The cause.** Both sides are unfolded to be compared. With the change known, `setRefusal` computes, and that side goes on to the next `match`; with `?changes` the other side stops at `setRefusal`. They never meet. Whether `job.quoted + by` fits a column isn't known, so `unknownValue` stops at the same place on both sides, and its arguments are compared.

**Where.** `crates/elab/src/unify/calls.rs`, `same_calls` and `Task::Fill` (SW-5454): when the arguments of two calls of one definition unify, that solution is kept only if the unfoldings meet as well. From reading, not tried: keep it also when the unfoldings fail, since equal arguments give equal calls. `meeting` (`structure.rs`) leaves out calls that are fields, `(f x).apply`, which is what all of these are.
