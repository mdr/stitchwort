# A third newcomer writes two services (SW-7934)

24 December 2026, 07:49 to 08:05. One agent (Fable) playing a backend programmer who has read the guide. Allowed until both services ran: `docs/guide/`, `docs/syntax.md`, `stitchwort search`, `doc`, `check`, `lint`, `test`, `run`, `audit`, and their messages. Not the compiler's source, std's source or the earlier reviews (past their first paragraph, to avoid their subjects). Compiler: batch 28's, with this branch's library.

## Summary

Both services were written, tested, proved and answering `curl` in **under ten minutes** (07:49 to 07:58), against the fifty the brief allowed. Nothing in the library had to be worked around, and no step sent me past the guide and `search`. The first trial's service chapter had holes and the second trial found the guide denying that a service could remember; chapters 12 and 13 as they stand now carried two new services of a different shape with chapter 6 for the tagged union, chapter 10 for `match name: e with`, and one grep of chapter 8 (for `Route.fixed`).

- [third-service/invoices.sw](third-service/invoices.sw), 238 lines with tests and proofs: an invoice has a customer and lines, a line has a tax rate that can't pass 100% and a quantity that can't be 0 (both proof fields, read from JSON checked). Five routes, a key in a header, a line limit from the environment. Six theorems, among them "what an invoice asks for is the sum of what its lines ask for" and "a line that is accepted raises the invoice by exactly that line".
- [third-service/ledger.sw](third-service/ledger.sw), 292 lines: accounts and money moved between them; the request body is a tagged union (`{"kind":"transfer",…}`), the state holds the accounts and the movements that made them. Five routes, a key, a per-movement limit from the environment. Six theorems, among them "a transfer neither makes money nor loses it", "money enters only by a deposit, whatever movement the service makes" and "a movement the service refuses changes nothing it knows" (about the handler, under `State` and `Throw`).

Every theorem passes `stitchwort audit` (0 failed, 0 with warnings, so none is vacuous), and the false variant of the last one is refused with a counterexample ledger.

What cost time was all in the proofs and the tools round them, none of it in the service code. In order of cost:

1. A fact about the whole service ("a GET changes nothing") can't be proved: `cases` runs out of steps inside `Http.Routes.respond`.
2. A lint hint, followed, broke a proof: `L-IF-NAME-UNUSED` says an unnamed `if` condition is still in scope for `arithmetic`, and for a `==` condition it isn't.
3. `rewrite rule, rule` with the same bare rule twice silently does nothing the second time; the failure shows up later, in `arithmetic`, as `foldLeft` terms.
4. The library has no lemma for a total after one element is replaced (`List.set`, `Map.insert`), which is what every "balances add up" proof needs.
5. A record update on a `let`-bound `State.get ()` inside a handler's lambda: "can't tell which record type this update is".
6. `Route.on` with a path that has no holes: the mismatch names `Http.FixedPath` and not `Route.fixed`.
7. Failed `arithmetic` shows `List.sum` as `foldLeft 0 Nat.add` and `foldLeft Add.zero Add.add`, two spellings of one thing.
8. A search pattern with `++` is refused until one side is given a type.
9. A proof field's refusal still reaches the client as source (`` `Rate` needs percent.toNat ≤ 100 ``): known, D4189.
10. Small: three imports for lemma namespaces, one at a time; `SafeNat.parse` gets no "did you mean `ofNat`"; the first `search` took 153 s; `L-SUM-BY` on a function whose theorems speak of `map` and `sum`.

## How it went

| Time | What | Lost |
|---|---|---|
| 07:49 | Start. Read chapters 12 and 13, and the imports of `desk.sw`. Started a first `search` in the background: 153 s, 766 MB, to check the library | 0 (it ran beside the writing) |
| 07:50 | `invoices.sw` written in one go, theorems and all. First `check`: the service and its tests have no error. Two proofs fail, as expected of first guesses | |
| 07:53 | Proofs done after four more checks: three missing imports (`Nat`, `List`, `Result`), a product of unknowns given to `arithmetic` as a fact, and one bare rule that rewrote one of two places. Both tests pass at their first run, with totals I had worked out by hand | 2 min |
| 07:54 | `lint`: six hints. Followed `L-IF-NAME-UNUSED`; a proof broke (finding 2). `lint --fix=sum-by` refused, with reasons | 2 min |
| 07:54 | `run` on port 18934 and twelve `curl` calls: every answer as the tests said. `kill PID`: `stopped` | 0 |
| 07:55 | `ledger.sw`, likewise. First `check`: a missing `Json` import, finding 5, then `SafeNat.parse` and finding 6 | 3 min |
| 07:56 | `sumSet` written (no library lemma: finding 4); finding 3 met while proving it | 3 min |
| 07:57 | The two conservation theorems check at the first attempt; the other two are `cases` | 0 |
| 07:58 | `run` on 18935 with a bad port, without the key, then fourteen `curl` calls; stopped by PID | 0 |
| 08:00 | One more theorem, about `Ledger.move` (first attempt). Another, about every GET, fails: finding 1 | 1 min, then gave up |
| 08:00 | `audit` of both: clean | |

The raw log is [third-service/log.txt](third-service/log.txt).

## Findings, dearest first

### 1. A fact about the whole service is out of reach (proof tools; a line for the guide)

The theorems above are about the rules and about one handler. The one a reviewer asks for next is about the routes together: looking never changes anything.

```stitchwort
def respond (request: Request): {Throw ApiError, Fail, State Nat} Response :=
  Http.Routes.respond
    [
      Route.fixed Get (Path.from "count") (() => Http.ok "${State.get ()}"),
      Route.fixed Post (Path.from "count") (() =>
        State.modify (n => n + 1)
        Http.ok "counted")
    ]
    request

theorem getChangesNothing ∀ (count: Nat) (request: Request) (looking: request.method = Get):
    (State.run count (() => Http.answer respond request)).fst = count :=
  cases
```

```text
[E-CASES-BUDGET] Error: `cases` took more than 20,000,000 evaluation steps without closing every case
     ├─[ std/Http/Routes.sw:502:7 ]
 502 │ ╭─▶       match path.read request request.path with
     │     Note 1: it split on 12: `request.path`, `request.method`, `Path.strip ["count"] request.path`, `value✝`, `"count" == head✝`, `(match Fits ((), tail✝) with …)`, `(Std.List.decEq Std.Char.decEq ['G', 'E', 'T'] request.method.name.chars).holds`, …
     │     Note 3: `(match …)` is a `match` written inside `Http.Route.on`, marked "this `match`" above; the compiler turned it into a function that source can't name. …
```

Two routes and a number, about ten seconds, and the message is about the library's inside ([probe](third-service/probe-routes-theorem.sw.txt); the ledger's five routes fail the same way). `request.method = Get` should decide it at once: the POST route can't fit. A newcomer has nowhere to go from here: there is no lemma to search for, since the natural one ("a request whose method is `m` is answered by a route for `m`, or by the library's 404 or 405") isn't in the library, and "split by hand with `match`" means matching on the library's private reading of a path.

Kind: a gap in the library's theorems, and a message. Fix: a law for `Http.Routes.respond` by cases of the route list (`respond [route, ..rest] request` is `route`'s handler when it fits and `respond rest request` when it doesn't; a route for another method doesn't fit), so a proof walks the list as the service wrote it; and chapter 13's last bullet ("the theorem is about `Desk.lend` alone") could say that this is today's limit and not the author's choice. `docs/proposals/proving-a-service.md` proves route theorems for a service with no state; nothing in the guide shows one.

Board: SW-7802 (backlog; `cases` opens `Http.Wire.head` and passes 20,000,000 steps) is the nearest, and may be the same cause. No ticket for a law about `Http.Routes.respond`.

### 2. `L-IF-NAME-UNUSED`, followed, breaks the proof it speaks of (bug in a lint)

```stitchwort
type Pos = { n: Nat, ok: 0 < n }

def named (n: Nat): Option Pos := if zero: n == 0 then None else Some { n, ok = arithmetic }

def unnamed (n: Nat): Option Pos := if n == 0 then None else Some { n, ok = arithmetic }
```

`lint` says of the first: ``drop the name `zero`: nothing uses it`` with the note "`if cond then … else …` puts the same condition in scope for `arithmetic` and `auto` unnamed". The second is that advice taken:

```text
[E-ARITHMETIC] Error: `arithmetic` can't prove `1 ≤ n`
   │ Note 1: facts: none in scope
```

`if n = 0` and `if n < 1` unnamed do give the fact; `==` doesn't ([probe](third-service/probe-if-name.sw.txt)). In `invoices.sw` I had named both conditions of `priced` out of caution, was told to drop the names, and lost two minutes finding that one of the two mattered. I wrote `= 0` in the end, which no newcomer would guess is different.

Fix: give an unnamed `==` condition's fact to the branches as the named one does (the hint's claim then holds); until then the lint must not fire where dropping the name changes what checks, as its own quick fix is meant to guarantee. Board: SW-6501 and SW-6704 (both done) are about this lint in other shapes; none is this.

### 3. The same bare rule twice in a `rewrite`: the second does nothing, silently (bug or message)

```stitchwort
theorem twoConsesGoal ∀ (x: Nat) (xs: List Nat) (same: xs.sum = 3): [x, ..xs].sum + 1 = [1, ..xs].sum + x :=
  rewrite List.sumCons, List.sumCons then arithmetic
```

```text
[E-ARITHMETIC] Error: `arithmetic` can't prove `x + xs.foldLeft 0 Std.Nat.add + 1 = (xs.foldLeft 1 Add.add) + x`
```

The first `List.sumCons` rewrote the left side. The second neither rewrote the right side nor said it found nothing; the right side reaches `arithmetic` unfolded to a `foldLeft` that starts from 1. With the arguments written, `rewrite List.sumCons x xs, List.sumCons 1 xs`, it checks ([probe](third-service/probe-rewrite-twice.sw.txt)). In `invoices.sw` the same habit worked for `List.mapAppend, List.mapAppend`, so there is no rule a newcomer can learn; and one bare `List.mapAppend` rewrote one of the two places that matched, which I only saw in the next error.

Fix: a rule used again either finds the next place or fails with `E-REWRITE-NOTHING`; a rule that leaves another match of the same shape behind could say so in a note. Board: SW-2034 (done) added notes for "replaced too much or too little"; SW-795 (backlog) is about filling unknown arguments. Neither names this.

### 4. No lemma for a total after one element changes (gap in the library)

`stitchwort search 'List.set, List.sum'` and `'Map.insert, List.sum'`: no matches. A ledger, a stock count and a scoreboard each need it once. Mine, twelve lines with its induction:

```stitchwort
theorem sumSet ∀ (xs: List Account) (i: Nat) (old new: Account) (found: xs.get i = Some old):
    ((xs.set i new).map (.pence)).sum + old.pence = (xs.map (.pence)).sum + new.pence
```

Fix (std): `List.sumBySet` in this shape for any `f` into `Nat` (stated with `+` on both sides, so no subtraction), `List.mapSet` (`(xs.set i x).map f = (xs.map f).set i (f x)`), and the `Map` twin for `m.insert` over a key that is there. This lemma is generic and belongs in std, not in a service. No ticket found.

### 5. A record update on what `State.get ()` gave, inside a lambda (inference; the message is fair)

```stitchwort
def each (pages: List Text): {State Book} List () := pages.map (page =>
  let book := State.get ()
  State.put { book | pages = book.pages ++ [page] })
```

```text
[E-CANNOT-INFER] Error: can't tell which record type this update is
   │ Note: add a type annotation, as in `(p: Person)`
```

Outside a lambda the same two lines check; in a route's handler, which is always a lambda, they don't ([probe](third-service/probe-update-in-lambda.sw.txt)). `let book: Book := State.get ()` mends it, and the note says so, but the row says `State Book` three lines up and the guide's own handlers only escape this by never naming the state. Fix: solve the `State` operation's type from the enclosing row before the update is checked; or have the note name the `let`. Board: SW-3309 (backlog) is the same cause for `Parse.one` ("the ability argument is known only from the enclosing row after the call"); this is a second, commoner case of it.

### 6. `Route.on` with a path that has no holes (message)

```stitchwort
Route.on Get (Path.from "total") (() => …)
```

```text
[E-TYPE-MISMATCH] Error: type mismatch
   │ expected `Path _`, but this has type `Http.FixedPath`
```

Chapter 12 only writes `Route.on`; `Route.fixed` is in chapter 8, which I found by grep. Fix: a note, "a path with no holes is routed with `Route.fixed`"; or let `Route.on` take a `FixedPath` and a `() →` handler. No ticket found (SW-7686 is another matter).

### 7. `List.sum` in a failed `arithmetic` (display)

From the first proof attempt in `invoices.sw`:

```text
`arithmetic` can't prove `((invoice.lines.map Line.net).foldLeft Add.zero Add.add) + … + ((invoice.lines ++ [line]).map Line.tax).foldLeft 0 Nat.add = …`
```

Two spellings of `.sum` in one line, neither the one I wrote; the note "differ only in `0` and `x.pence`, and no fact connects them" is about the accumulator of a fold the reader never sees. The goal view shows `.sum` (its "computes to" line too), so this is the message's own printing. Fix: fold `xs.foldLeft 0 Nat.add` and `xs.foldLeft Add.zero Add.add` back to `xs.sum` in `E-ARITHMETIC`, as goals do. Board: SW-2155 (backlog) asks what read-back left of `sumBy`'s `foldLeft` form; this is an instance for it.

### 8. `search` with `++` in the pattern (message is good; the default could be better)

`search --rewrite '(_ ++ _).sum'` answers ``[E-TYPE-MISMATCH] `++` joins two texts or two lists … give one side a type: `(xs: List Nat) ++ ys` ``. The fix it names works and found `List.sumAppend`. But the pattern ends in `.sum` and the next one I tried ended in `.map _`, neither of which a `Text` has, and a search has no reason to choose: fix, search both readings and show what either finds. No ticket found.

### 9. A proof field's refusal is still source code to the client (known: SW-7783, D4189)

`{"percent":120}` read as my `Rate` is refused with `` `Rate` needs percent.toNat ≤ 100 ``. In `invoices.sw` I kept that from clients by taking a `NewLine` of plain numbers and refusing in my own words (`tax_over_100`), which is twenty lines a type with words of its own would save. The trial adds nothing to D4189 beyond a second service that had to write the same wrapper.

### 10. Small things, each under a minute

- **Imports for lemmas** (message good, three round trips): `Nat.leMulLeft`, `List.sumCons` and `Result.okInjective` each need `import Std (Nat)` and so on, although `Nat`, `List` and `Result` are usable without. Each error names the import; they arrive one check at a time when the proofs depend on each other. Chapter 12 uses `Result.okInjective` in `quoteNeverOver` and the snippet doesn't show the import.
- **`SafeNat.parse`** (my guess, after chapter 12's `Weight.parse`): `` no function `parse` in `SafeNat` `` with no nearest names. `search 'Nat → Option SafeNat'` found `ofNat`. Fix: list the type's functions of that shape. SW-3581 (backlog) is the general "did you mean" for members.
- **The first `search`** took 153 s and 766 MB with a dozen lanes running. Known: SW-7782 (done) and SW-7810 (backlog, share the library's cache between folders). Later searches took about 5 s.
- **`L-SUM-BY`** fires on `Invoice.net` and `Ledger.total`, whose theorems are stated with `map` and `sum`. `lint --fix=sum-by` tried, refused and said why in a line each ("would cause an error in `Invoice.grossIsSumOfLines`"), which is exactly right; but the hint stays for good. I left it.
- **A product of unknowns in `arithmetic`**: the message says "a product of two unknowns isn't linear" and stops. One more line, "give the fact about the product: `arithmetic [Nat.leMulLeft …]`", would have saved a search. The search for it listed `Std.Cost.mulLe` and `Std.Nat.leMulLeft`, which state the same thing.
- **`check` doesn't run tests and `test` doesn't fail on a wrong theorem without tests**: I ran both each time, as the brief's notes warned.

## What worked well

- **The service code had no errors of substance in either file.** Each was written whole without running anything, and the first `check` of each found only imports and findings 5 and 6. Types with proof fields, a tagged union as a request body, types holding each other, `let … else` refusals, `Http.refuseWith` with a marked type as details, a guard before the routes, settings with a `Secret`: all as chapters 12 and 13 show them.
- **The tests passed at their first run** in `invoices.sw`, and in `ledger.sw` the one failure was a body I had left as `?` to see what the library says for an unknown `kind`: ``kind: no case "gift": expected "deposit" or "transfer"``. The failed comparison printed both lists and "first difference at .Ok.value[9][4]: '{' vs '?'".
- **`curl` showed nothing the tests hadn't.** `quantity: expected a whole number, found 1.5`, `unitPence: expected a whole number from 0 to 9007199254740991, found -3`, `missing field "kind"`, ``last: expected a whole number, got 'x'``, 405 with `allow`. A bad `LEDGER_PORT` and a missing `LEDGER_KEY` each stopped the program before it listened, with my words and status 1. `kill PID` printed `stopped`.
- **`audit`** told me none of the twelve theorems was vacuous, and the counterexample to the false variant of `refusedChangesNothing` was a real ledger with a real deposit.
- **Messages named the fix** for every missing import, the unreachable `[]` arm ("the arm can be deleted"), and `rewrite a then rewrite b` ("write a comma here").

## The proofs, and how hard they were

| Theorem | Says | Proof | Attempts |
|---|---|---|---|
| `Line.taxAtMostNet` | rounded tax never passes the price | `arithmetic` with one fact about a product | 3 |
| `Invoice.grossIsSumOfLines` | the total is the sum of its lines | a 6-line induction (`sumBoth`) | 3 |
| `Invoice.addRaisesByLine` | an accepted line adds exactly itself | two `match`es as the handler decides, a `rewrite`, `arithmetic` | 4 |
| `Invoice.paidIsClosed` | a paid invoice takes no line | `cases` | 1 |
| `pricedIsSound` | whatever is asked, an accepted line is for something and taxed at most its price | the line's own proof fields | 1 |
| `Ledger.transferKeepsTotal` | a transfer keeps the total | four named `match`es, `List.getSetOther`, `sumSet` twice, `arithmetic` | 1 |
| `Ledger.depositAddsPence` | a deposit adds what was paid | one `match`, `sumSet` | 1 |
| `Ledger.noOverdraft` | more than the balance is refused, with the figures | `cases` | 1 |
| `Ledger.moveAddsWhatIsPaidIn` | whatever movement the service makes, the total rises by what it paid in | the handler's decisions as `match`es, then the two above | 1 |
| `refusedChangesNothing` | a refused movement leaves the state as it was (handler, `State`, `Throw`) | `cases` | 1 |
| `sumSet` (helper) | finding 4 | induction, 12 lines | 3 (finding 3) |
| `getChangesNothing` | a GET changes nothing | not proved (finding 1) | 1, abandoned |

Easier than I expected, by a wide margin. Chapter 12's recipe (one `match` for each decision the function makes, in its order, then `rewrite <- Result.okInjective`) carried over unchanged to four theorems, and `match name: e with` gave the equation each lemma wanted. `pricedIsSound` needed no proof at all, since the type already holds the facts, which is the best advertisement the trial found for proof fields. `cases` closed the handler theorem under two abilities at once. The cost was all at the edges: sums (findings 3, 4 and 7) and the step from a handler to the routes (finding 1). The statement that matters most for a ledger, conservation over any sequence of requests, follows from `moveAddsWhatIsPaidIn` by an induction I didn't write; it would be about `Ledger.move`, not about the service as served, for finding 1's reason.

## Against the two earlier trials

Checked by running each on batch 28's compiler.

| Earlier finding | Now |
|---|---|
| Trial 1, 1 and 5: chapter 12 has no query parameter, no refusal details | Mended: `quotes.sw` has both (SW-7780) |
| Trial 1, 2: `ok = byComputing` on a closed statement gives no help | Mended: the message offers `byDecision` and "or leave `ok` out" |
| Trial 1, 3: `points.tail` | Mended: "for the list without its first item, write `.drop 1`" |
| Trial 1, 4 and mistake 5: a handler with an ability of its own; rows printed as `Ops (Std.Effect.Plus …)` | Mended as far as it can be without rows as arguments: `Http.serveWith`, chapter 12's "Handlers that do more", and the mismatch now reads "this performs `IO`: its row is `{IO \| _}`" (SW-7784). The language gap remains: SW-7733, SW-7761 (backlog) |
| Trial 1, 6: a failed response comparison prints bytes | Mended: `body = "{\"free\":[{\"percent\":5}]}".utf8` and "first difference at .body[9]" |
| Trial 1, 7: a proof field's refusal is source | Remains: SW-7783 (review), D4189. Finding 9 |
| Trial 1, 8: `search` slow at first, `Float` warnings | `--at` wasn't needed, so the warnings weren't rerun (SW-7782 is done). The first run remains slow (SW-7810) |
| Trial 1, 9: the handler theorem's recipe | Mended: chapter 12 says where `cases` closes a refusing branch; no goal of mine showed `Std.Effect` |
| Trial 1, 10: `10005e-1`, "isn't a Nat" | Mended: "found 1.5", "expected a whole number, got 'x'" |
| Trial 1, mistakes 6 and 9: `E-AUTO-FALSE` without a reason | Mended: "the first item it is false for is `'C'`, a capital letter"; "the check stops with \"the target starts with a slash\"" |
| Trial 2, 1: the guide denies that a service can remember | Mended: chapter 13 |
| Trial 2, 2: a fact about the whole desk | Not rerun. My sums over a changed list went through by hand; finding 1 is the next step of the same wish |
| Trial 2, 3: `Http.Routes {State Nat}` read as a record update | The message is mended ("a row of abilities can't be a type's argument"); the gap remains (SW-7733) |
| Trial 2, 4: `List Nat` can't take `@[json.digits]`; `Map SafeNat Tool` refused | `Map SafeNat Tool` now checks. `@[json.digits] counts: List Nat` is still refused; no ticket found |
| Trial 2, 5: `NoSuchTool.refuse` in an `else` | Mended: "with the constructor before the dot it isn't run: write `Refusal.refuse NoSuchTool`" |
| Trial 2, 6: `search header` | Mended: "to search for `header` in names, quote it" |
| Trial 2, 7: `Http.Test.delete`, `Hole.bool`, `doc State.run` | All three mended |

So of the two trials' ranked findings, what remains is what waits on a decision or a design (rows as a type's argument; a type's own words) and the first search. Everything that was a message or a missing page is mended.

## Matt's open decisions

Not argued again; only whether the trial bears on them.

- **D4189** (a type's own words for a refused value): yes, as finding 9. A second service wrote a wrapper type and a refusal by hand to keep source out of its answers.
- **D4196** (a route that gives back a value): yes, slightly. All ten handlers end in `Http.ok (…)` or `Http.created (…)` round a value of a marked type, and the OpenAPI document can't say what they answer.
- **D4192** (Content-Type): an observation only. Every `curl -d` above sent `application/x-www-form-urlencoded`, and the body was read as JSON.
- **D4190, D4191, D4194, D4195, D4197**: the trial didn't touch them. (For D4194: no request of mine had two problems the library would find.)

## Would I choose it?

For these two services, yes, without the reservations the earlier trials ended on: state, settings, a key and handlers with abilities are in the guide now and worked as written. I have not had "a transfer keeps the total" and "a refused request changes nothing" checked for every input in another language at the price of a quarter of an hour. What I'd want next is the last step of that: the same sentences said of the service as served, every route at once (finding 1).
