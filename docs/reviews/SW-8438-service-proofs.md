# What a proof about a service is made of (SW-8438)

25 December 2026. The sixth newcomer wrote a 299-line service and 566 lines
of rules about it. This paper counts what such lines are for, and tries by
hand what the library could take over. "Measured" was checked with batch 65's
compiler; "predicted" was not tried.

**In short.** About a third of the lines only follow the program or
carry a write's result about; a fifth are thinking. Library laws and a
flatter way to write the walk took the theatre's rules from 566 lines to
396, with every rule, handler theorem and top theorem word for word the
same (measured). Rules the database enforces itself come down to about a line
for each write (measured on two programs). They are not quite free.

## 1. The counts

A script sorted each line, by the theorem it is in and what it calls. I
spot-checked one program and saw a few lines in the wrong kind, so the counts
are approximate. Blank lines are left out.

| Lines that… | theatre (6th) | desk (2nd) | race (1st) | loans | workshop | stockroom | all |
|---|--:|--:|--:|--:|--:|--:|--:|
| state the rule | 26 | 11 | 2 | 11 | 3 | 6 | 59 (4%) |
| **walk through the program** | 93 | 60 | 45 | 32 | 38 | 27 | 295 (21%) |
| **say what a write did or a read found** | 76 | 49 | 18 | 9 | 13 | 21 | 186 (13%) |
| **general facts about lists** | 38 | 0 | 0 | 0 | 0 | 0 | 38 (3%) |
| state lemmas and handler theorems | 94 | 55 | 18 | 19 | 24 | 18 | 228 (16%) |
| reason about the rule itself | 112 | 59 | 27 | 25 | 17 | 5 | 245 (17%) |
| go from handlers to the service | 30 | 41 | 43 | 48 | 17 | 3 | 182 (13%) |
| comments and imports | 59 | 43 | 20 | 27 | 39 | 9 | 197 (14%) |
| total | 528 | 318 | 173 | 171 | 151 | 89 | 1430 |

Loans leaves out its three theorems about an answer's contents. The third,
fourth and fifth trials left no such proofs in the repo.

The three bold kinds, 519 lines (36%), are ceremony: every author writes them,
and they say nothing about the rule. About 100 of the 630 walk, write and
service lines repeat another line of the same file.

## 2. Proposals, in order of lines saved for their cost

### A. Teach the flat walk (documentation only)

**Problem.** The guide shows a `match` for each read and write, each a level
deeper, with a `=> before` arm for each way out.
**Change.** `let … else` already works in a proof. The workshop's `finished`,
before and after:

```
match Sql.Closed.aroundIs with
  | Witness closed same =>
    rewrite same then
      match found: (jobById id).first.means way shop with
        | None => before
        | Some job =>
          match saved: (finish id bill.pence.toNat).apply shop with
            | Ok after => finishCharged shop after id bill.pence.toNat before saved
            | Err clash => before
```
```
let (closed, same) := Sql.Closed.aroundIs
rewrite same then
  let Some job := (jobById id).first.means way shop else before
  let Ok after := (finish id bill.pence.toNat).apply shop else before
  finishCharged shop after id bill.pence.toNat before auto
```

**What it does (measured).** The body goes from 9 lines to 5, and 221 ms to 269
ms. The theatre's `cancelled` goes from 15 to 7. Across the workshop, 11 lines go.
**Limits.** `let … else` can't name what it learned, so `auto` must find
it, slowly: the theatre's `ordered` takes 5.3 s flat, 2.0 s with named matches
(31 lines against 42). So teach it for short handlers. For a read given the wrong
`way`, the nested form says which `way` the goal has; the flat one doesn't.

### B. Laws for finding, looping and counting (library only)

**Problem.** Each author proves again that a found row is in the table and has
the value asked for, what a loop of adds did, and how the count changed.
**Change.** Eight laws: `firstWhereIs`, `readWhereIs`, `forEachAdded` (the loop,
handing over the finished `AddedEach`), `addNew` (a new number is no earlier
row's), `addedCount`, `addedOthers`, `addedThere`, `filterFewer`; and an instance
that finds the loop's four `byComputing` arguments. Three lines about a found seat
become `readWhereIs Seats.table .show number way theatre seat found`.

**What it does (measured, A and B together on the theatre).**

| Code lines, no comments or blanks | before | after |
|---|--:|--:|
| helper lemmas | 87 | 1 |
| what each write keeps | 124 | 94 |
| the three handlers that write | 94 | 67 |
| `weaker`, `ruleOnly` (the library has `.keeps` since SW-8422) | 10 | 0 |
| rules, routes and the rest | 154 | 154 |
| **all** | **469** | **316** |

About 20 of the 153 are A's, and 10 are already in the library. The whole file
takes 7.3 s with named matches (407 lines) and 10.3 s flat (396), against 7.7 s
before. The laws are about 120 lines of library. The saving is from one
program, the one the laws were drawn from, so expect less elsewhere.

### C. Rules the tables declare (library only)

**Problem.** "Every line belongs to an order" is a foreign key the database
enforces, and the model tests it at every write, yet authors prove it by hand.
**Change.** `Enforced table state` says that the table's keys are distinct and
each reference points at a row, read from its declaration. One law for each kind
of write says that a saved write keeps any rule that follows from what was tested.
`pointsAt` turns the result back into the author's words:

```
def Tables.kept (shop: Shop): Prop := Enforced Orders.table shop ∧ Enforced Lines.table shop

addEachKeeps Tables.kept Lines.table (lineOf order) asked
  (addKeeps Tables.kept Orders.table before saved (_ _ _ _ => auto))
  allowed
  (_ _ _ _ => auto)
```

**What it does (measured).**
- *Order with its lines* (`sql-keeps-list.sw`): those 4 lines and the definition
  replace two lemmas of 31 lines (one of them, 15 lines, also serves the
  example's other promise). The handler's proof takes 0.86 s.
- *Workshop `finished`*: both tables' keys and the charge's reference are kept,
  with no reasoning by the author. The handler takes 0.27 s, its write 0.18 s.
- *Theatre `cancelled`*: the write's proof goes only from 34 lines to 26. Its rule also
  says that a ticket's seat is for the same show, which no key says.

**Limits.** It isn't "once for the whole service": each write needs its line,
because nothing can be proved about every program at once (SW-8157) and a
hand-made `Sql.Write` promises nothing. Both tables must declare the link: I had to
add `referredToBy` to the example's orders. A nullable reference needs its own law.
The whole theatre was not redone this way; I predict 15 to 25 fewer lines.

### The other two common rules

**No more than N of a kind** gets B's counting laws; what is left is the author's.
**A sum agrees** has `addSum` and `setSum` already: the stockroom needs 5 lines of
reasoning, and its ceremony is walk (27) and reads (21), for A and B. Not rewritten.

### What didn't work

- **`cases` on a whole handler** ran out of its 20 million steps after 36 s, since it
  splits inside the reads. SW-8396 (split on the read as written) comes first.
- **A law that hides `aroundIs`** saves one line a handler. With a test missing from the
  handler, the check passed 110 s without finishing, against 25 to 30 s. Dropped.
- **Putting the write's proof inside the handler** saves 20 more lines, but the same
  mistake again passed 110 s. Keep them apart.

## 3. What a mistake is told (measured)

| Mistake | Today | With the proposal |
|---|---|---|
| theatre: handler lacks the "too many" test | type mismatch at that arm, 25 s | the same message at that line, 28 to 30 s |
| theatre: seats read by `.id`, not `.show` | names both columns, 11 s | the same, 29 to 31 s |
| workshop: `finish` doesn't charge | "what `byComputing` is to prove isn't known here" | the same |
| C: table lacks `refersBy` | not tried | "can't decide" with the reference named, 1.3 s |
| C: target lacks `referredToBy` | not tried | "can't decide" with the reference named, 1.8 s |
| C: the wrong column followed | not tried | both rules in the author's words, 0.5 s |

A missing test is poorly told in every form: the message shows the inside of
`runPure (handle …)` and never says that the program has no such test.

## 4. How far to trust the savings

Earlier proof tools varied widely: `byFacts` cut its pilot files' theorem lines by
0.3% (SW-4515), `byWalking` took 871 lines to 241 where it fitted (SW-4477). So B and
C should each be tried on the desk trial, which they were not drawn from, before the guide is rewritten round them. If the desk's 49
lines about reads and writes don't fall by a third, stop at `firstWhereIs`,
`readWhereIs` and `forEachAdded`.

## 5. What to build, in order

1. **A**: guide chapter 15 shows the flat walk for short handlers.
2. **B**: the laws in std, with the desk trial as the test.
3. **C**: `Enforced`, a law for each kind of write, and `pointsAt`; then the guide says
   which rules come from the tables. The names need care: `insertKeeps`, `setKeeps`
   and `deleteKeeps` already mean "the rest of the model is as it was".
4. **SW-8396**, then try `cases` on a handler again.
5. **Compiler**: a missing test in a handler's proof gets a message about the program;
   `arithmetic` reads what `let … else` learned, as `auto` does.

**For Matt, new syntax:** a name for what a `let … else` learned, such as
`let read: Some show := … else before`, which is an error today. It would make the flat
form as quick as the nested one (predicted from the 2.0 s above). Nothing in A, B or
C adds syntax or refuses a program accepted today.

The trials' laws are 220 lines, `SW-8438-table-rules.sw.txt` beside this paper. The rewritten
theatre checks against them there, and `audit` passes its top theorem.
