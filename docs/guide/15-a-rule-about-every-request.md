# 15. A rule about every request

The workshop of [chapter 14](14-a-service-with-a-database.md) works, and its tests pass. But tests try some requests. A theorem can speak of all of them. This chapter proves one about the same program, [examples/workshop.sw](examples/workshop.sw), and needs [chapter 10](10-proofs.md).

## The rule, and the steps

Every finished job of the workshop has its charge. The database can't hold this rule as a constraint, because it is about two tables:

<!-- snippet: workshop.sw#rule -->
```stitchwort
--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id
```

It is a statement about a `Shop`. The claim is that if it holds before a request it holds after, whatever the request is, and whatever other requests do meanwhile.

In short, this is what to write, in this order:

1. **The rule**, a `Prop` about the model. The proof will know what the rule says of the shop and no more, so put in what else it needs: most often, that no two rows have the same number ([What you may take for granted](#what-you-may-take-for-granted)).
2. **A theorem for each write**: if the rule held, and the write was saved, the rule holds.
3. **A theorem for each handler that writes**: `Sql.keeps`. It is the handler's own cases, with step 2 in them.
4. **One for the service**, for any rule, with a line for each route; and then yours, from it and step 3.
5. **One for any number of requests at once**, a line long.
6. **One that an empty shop keeps the rule**, so that the others aren't about nothing.
7. **A question for `main`**, if the database may have rows already: do they keep the rule? And a theorem that it is the right question.

The next six sections do steps 2 to 7 for the workshop.

Keep to a theorem for each handler. A mistake is then shown at the handler it is in, and mostly in seconds. In one big proof the check can take minutes to reach it. While you work on one theorem, `stitchwort check --only finishedAnswers workshop.sw` checks that one. In a project, give the theorem's full name and no file.

A large number that the program counts down from, such as the 1000 of `pages 1000`, is a parameter in a theorem (`most`, for `pages most`). Written out, the proof may go through all thousand steps.

## The writes

<!-- snippet: workshop.sw#writes-keep -->
```stitchwort
--| Finishing keeps the rule: the job it marks is the one it charges for.
theorem finishCharged ∀ (shop after: Shop) (id pence: Nat) (before: shop.Charged)
    (done: (finish id pence).apply shop = Ok after):
    after.Charged :=
  (rewrite (finish id pence).savedIs shop after done then
    (j member wasDone =>
      match List.memMapIf _ _ _ j member with
        | (old, _, Inl (isIt, same)) => (_, Inl byComputing, rewrite same then (Sql.isSound .id id old isIt).flipped)
        | (old, wasThere, Inr (_, same)) =>
          match before old wasThere (rewrite <- same then wasDone) with
            | (c, cMember, cIsIts) => (c, Inr cMember, rewrite same then cIsIts)))

--| Booking keeps the rule, whichever number the database gives: the new
--| job isn't done.
theorem bookCharged ∀ (shop after: Shop) (bike owner: Text) (id: Nat)
    (before: shop.Charged) (done: (book bike owner).Allows shop (Ok (id, after))):
    after.Charged :=
  (rewrite (book bike owner).savedIs shop id after done then
    (j member wasDone =>
      match member with
        | Inl isNew => Void.impossible (Bool.falseNotTrue (rewrite <- isNew at wasDone then wasDone))
        | Inr old => before j old wasDone))
```

`done` says that the write was saved, and that `after` is the shop it left. Both proofs begin the same way. A write carries `does`, the model it leaves when it is saved, and the law `savedIs` says so (for an add, given the number). After that one rewrite the goal is about the tables as the write changed them. The table that the write didn't touch is as it was, by computing. What is left is the rule's own argument.

`finish` is two writes joined with `.then`, and `savedIs` takes them at one go. To speak of each by itself, `let (middle, first, second) := Sql.Write.thenSaved one other shop after done` gives the shop between them, and that each was saved.

For `finish`, a job in the changed table is one of two things, and `List.memMapIf` splits them. Either it is the one just marked, whose charge was just inserted. Or it is an old one, unchanged, whose charge is still there.

`book` is an add, so its `done` is about `Allows` and not `apply`. That stands for every outcome a database may give: the job saved under any number no job had. The new job isn't done, and nothing leans on which number it got.

## The handlers

<!-- snippet: workshop.sw#handlers-keep -->
```stitchwort
--| Booking a job keeps the rule, with other requests using the database too.
theorem bookedKeeps ∀ (shop: Shop) (way: Sql.Way) (booking: Booking) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => booked booking)) :=
  match ran: (book booking.bike booking.owner).onModel way shop with
    | Ok (id, after) =>
      bookCharged shop after booking.bike booking.owner id before (Sql.Add.onModelSaved _ way shop after id ran)
    | Err clash => before

--| And so does finishing one.
theorem finishedKeeps ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (bill: Bill) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => finished id bill)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    let Some job := (jobById id).first.means way shop else before
    let Ok after := (finish id bill.pence.toNat).apply shop else before
    finishCharged shop after id bill.pence.toNat before auto
```

`Sql.keeps Shop.Charged shop way body` says that `body`, begun in `shop`, keeps the rule while others use the database too. `way` stands for what the database is free to choose, as in chapter 14's tests, but here it is any way at all. `Sql.outcome` turns a refusal and a failure of the handler into values, so that what is left uses only the database.

Each proof follows its handler. It takes what each step was answered, with `match` or with `let … else`:

| The handler's step | In the proof |
|---|---|
| `query.first.fetch` | `query.first.means way shop` |
| `query.fetch`, all the rows | `query.reading.means way shop` |
| `query.any.fetch` | `query.any.value shop` |
| the `fetch` of a total | its `.value shop` |
| `write.save` | `write.apply shop` |
| `add.save` | `add.onModel way shop` |

After the first read, or after an add, `way` needs a word more: see [Two reads, and a write between them](#two-reads-and-a-write-between-them).

`booked` splits on what the add was answered, and `Sql.Add.onModelSaved` turns a saved one into what `bookCharged` asks. `finished` has a transaction, which the proof opens with the two lines about `Sql.Closed.aroundIs`. They are the same in every such proof that goes on with `let … else` or `match`; `cases` needs neither. Then each `let … else` is a step that may end the handler: where it ends, nothing was written and the shop is as it was, which is `before`. What such a line learned has no name, so `auto` stands for it: here, that the write was saved. `arithmetic` needs no word for it: below `let True := seats ≤ free else before`, it knows that `seats ≤ free`.

**For a longer handler use `match`**, and name what it learned: `match saved: … with | Ok after => … | Err _ => before`. With much to look through, `auto` can take seconds where a name takes none. And if a read is given the wrong `way`, only `match` lets you see which one it wants ([Two reads](#two-reads-and-a-write-between-them)).

**Laws of your own.** You can also prove one law for a test, one for a read and one for a write, and nest them, each given the rest of the proof as a function. On a large handler such a proof can check quicker than `match`es. But where the rule is wrong it takes long to say so, and most of all where the rest of the handler is left as `_`: a wrong rule about a handler of three tests and a write took 29 seconds to be refused that way, and 0.9 with `match`es. So find out with `match` whether the rule is true. Where each write keeps the rule from any state that does, whatever was read before it, the library has such laws: `Sql.Steps`, and `.step` for a write ([chapter 16](16-somebody-elses-api.md#a-paid-order-stays-paid)). If the handler is too long for one theorem, give each stage of it a name, as a function of its own, and prove a theorem for each: that wrong rule was then refused in 0.4 seconds.

A handler that answers one clash differently, as chapter 14's `hired` does, needs an arm for each here too: `Err (Taken _) => before`, then `Err _ => before`.

**Write it a step at a time.** Put `?` in both arms of the newest `match`, check, and only then fill them in. The check takes a second or two and shows both goals. If the `match` is right, each goal has gone on to what the handler does in that arm. If it is wrong, both are the same long goal, still waiting for the read: the `match` split on something the handler doesn't do there.

With the arms filled in, such a mistake is first shown at the end of the last arm, and `check` may go on for minutes trying other ways to accept the proof. You need not wait: stop it, and go back to `?` in the arms.

**A handler that reads the clock** is given a time: write `Sql.outcomeAt now (() => …)`, which stops the clock at `now`. With `Sql.outcome` the theorem is refused, "this function may perform `Clock`", also when a handler that was proved long ago begins to read it. If one handler of a service reads it, the theorem for the service is about `outcomeAt`. A theorem about another handler can stay as it is: `Sql.keepsWithClock (bookedKeeps shop way booking before)` is the same fact with `outcomeAt`.

That needs a handler with a name and a type. One written in the list of routes, `(new => answered (book new.bike))`, takes its abilities from `respond`. Once another handler reads the clock it has `Clock` too, and a theorem about `answered (book bike)` by itself no longer fits, though nothing in this handler changed. A `def` whose type says `{Sql Shop, Fail, Throw ApiError}` stays as it is.

**A handler that makes a token** is given a source of random bytes, which is any function at all: write `Sql.outcomeFrom source (() => …)`. `source 0 32` is the answer to the handler's first call for bytes, if it asks for 32, and `source 1 32` to its second. This is [chapter 14's sign-up](14-a-service-with-a-database.md#signing-in):

<!-- snippet: signing-in.sw#sign-up-keeps -->
```stitchwort
--| Signing up keeps the rule, whatever the system gives for a token.
theorem signUpKeeps ∀ (shop: Shop) (way: Sql.Way) (source: Entropy.Source) (new: NewOwner) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcomeFrom [r := ApiError] source (() => signUp new)) :=
  match source 0 32 with
    | None => before
    | Some bytes =>
      let hash := Crypto.sha256Hex (Crypto.hex bytes)
      match ran: (newOwner new.name hash).onModel way shop with
        | Err _ => before
        | Ok (id, after) =>
          newOwnerHomed shop after new.name hash id before (Sql.Add.onModelSaved _ way shop after id ran)
```

The first `match` is the call for the token: with no bytes the handler fails, and has changed nothing. With some, the theorem holds whatever they are, so whatever the token is and its hash. A proof leaves the hash of a token it doesn't know as it is written. `Sql.outcomeFrom` takes `[r := ApiError]` here because this handler refuses nothing, so nothing else says what a refusal would be.

If one handler of a service makes a token, the theorem for the service is about `outcomeFrom`. `Sql.keepsWithEntropy` turns a theorem about another handler into that, as `Sql.keepsWithClock` does for the clock. The rest is as for a service that draws nothing:

<!-- snippet: signing-in.sw#every-request -->
```stitchwort
--| Whatever is asked of the service, and whatever the system gives for a token,
--| every job is still for an owner there is.
theorem everyRequestKeeps ∀ (shop: Shop) (way: Sql.Way) (source: Entropy.Source)
    (request: Request) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcomeFrom source (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps Shop.Homed shop way (Sql.outcomeFrom source (() => answer ())))
    (error => before)
    (
      Route.fixedHandles before,
      Route.handles (new => signUpKeeps shop way source new before),
      Route.handles (new => Sql.keepsWithEntropy (bookedKeeps shop way request new before)),
      Route.handles (id => Sql.keepsWithEntropy ((shownOnlyReads request id).keeps before)),
      Route.fixedHandles before,
      ()
    )
```

[Many requests at once](#many-requests-at-once) go as below, with a source for each: `turns` is a `List (Sql.Turn (Entropy.Source, Request))`.

In a service that reads the clock and makes tokens, use `Sql.outcomeAtFrom now source` for every handler. Only in one that does both: of a service that never reads the clock it isn't proved from the routes, and the error says to use `outcomeFrom`. `Sql.keepsWithClockAndEntropy` takes the theorem about a handler that does neither, and `Sql.keepsAtWithEntropy` one about a handler that only reads the clock. [sql-keeps-entropy.sw](../../examples/accept/sql-keeps-entropy.sw) is such a service.

**A handler that asks who is calling** has one `match` for each thing `signedIn` looks at, and then its own. This is chapter 14's `booked`:

<!-- snippet: signing-in.sw#booked-keeps -->
```stitchwort
--| Booking a job keeps the rule, whoever asks: a request with no token, or
--| with one that finds nobody, changes nothing.
theorem bookedKeeps ∀ (shop: Shop) (way: Sql.Way) (request: Request) (new: NewJob) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcome (() => signedIn request (booked new))) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (ownerBy token).first.means way shop with
          | None => before
          | Some owner =>
            match ran: (bookJob new.bike owner.id).onModel way shop with
              | Err _ => before
              | Ok (id, after) =>
                bookHomed shop after new owner id before
                  (ownerFound shop way token owner found)
                  (Sql.Add.onModelSaved _ way shop after id ran)
```

`found` is what makes the new job's owner one the shop has, which `ownerFound` says.

**With several handlers behind the sign-in**, prove its part once, for any rule and any handler. What is left to say of each is what it does itself, for an owner the shop has:

<!-- snippet: signing-in.sw#signed-in-keeps -->
```stitchwort
--| A handler behind `signedIn` keeps a rule if what it does in the transaction,
--| for an owner the shop has, keeps it.
theorem signedInKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (request: Request)
    (handler: Owner → {Sql Shop, Fail, Throw ApiError} Response) (before: rule shop)
    (inside: ∀ (closed: Sql.Closed) => ∀ (owner ∈ shop.owners) => Sql.Within rule
      (left _ => rule left)
      closed
      shop
      shop
      way.asked
      (() => handler owner)):
    Sql.keeps rule shop way (Sql.outcome (() => signedIn request handler)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (ownerBy token).first.means way shop with
          | None => before
          | Some owner => inside closed owner (ownerFound shop way token owner found)

--| `bookedKeeps` again, with only what `booked` itself does left to say.
theorem bookedInside ∀ (shop: Shop) (way: Sql.Way) (request: Request) (new: NewJob) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcome (() => signedIn request (booked new))) :=
  signedInKeeps shop way request (booked new) before (closed owner there =>
    match ran: (bookJob new.bike owner.id).onModel way.asked shop with
      | Err _ => before
      | Ok (id, after) =>
        bookHomed shop after new owner id before there (Sql.Add.onModelSaved _ way.asked shop after id ran))
```

`Sql.Within` is said of what is left of a transaction, here all that `booked` does. It is proved as a handler is, with `way.asked`, since the owner was read before it. `inside` is given the owner that was found and that the shop has it, and no arm is left for a request with no token.

The service's `shown` only reads, and takes no `match`. The proof is one line, that nothing in it writes:

<!-- snippet: signing-in.sw#shown-reads -->
```stitchwort
--| Looking at a job only reads, whoever asks.
theorem shownOnlyReads ∀ (request: Request) (id: Nat): Sql.OnlyReads (() => signedIn request (shown id)) := rule =>
  cases then Sql.Steps.transaction cases
```

`(shownOnlyReads request id).keeps before` is then its proof in the service. [Handlers of other shapes](#handlers-of-other-shapes) has the line for each kind of handler that only reads.

**A theorem can name the service's own run from the start.** `booked` asks for no random bytes, so `bookedKeeps` says `Sql.outcome`, and the service's theorem carries it over with `Sql.keepsWithEntropy`. It may as well say `Sql.outcomeFrom source (() => signedIn request (booked new))`, with `source: Entropy.Source` among its parameters. The proof is the same, line for line, and in the service `bookedKeeps shop way source request new before` then stands as it is, with no law to carry it. The same goes for `Sql.outcomeAt now` and the clock. The laws are for a theorem that has to say `Sql.outcome`: one about a loop that comes from `Sql.Steps.keeps`, or one that a service without random bytes uses too.

## The service

<!-- snippet: workshop.sw#every-request -->
```stitchwort
--| Whatever is asked of the service, it keeps any rule that its two writing
--| handlers keep, with other requests using the database too. Proof idea: the
--| law of whole services (`Http.Routes.everyHandler`) asks one proof for each
--| route; a refusal, or a route that only reads, leaves the shop as it was.
theorem everyRequest ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (request: Request) (before: rule shop)
    (books: ∀ (booking: Booking) => Sql.keeps rule shop way (Sql.outcome (() => booked booking)))
    (finishes: ∀ (id: Nat) (bill: Bill) => Sql.keeps rule shop way (Sql.outcome (() => finished id bill))):
    Sql.keeps rule shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcome (() => answer ())))
    (error => before)
    (
      Route.handles books,
      Route.handles ((id, bill) => finishes id bill),
      Route.handles (owner => before),
      Route.fixedHandles before,
      Route.fixedHandles before,
      ()
    )

--| Whatever is asked, every finished job still has its charge.
theorem everyRequestKeepsCharged ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => respond request)) :=
  everyRequest shop way request before
    (books := booking => bookedKeeps shop way booking before)
    (finishes := id bill => finishedKeeps shop way id bill before)
```

The first theorem is about no rule in particular. It says that the service keeps any `rule` that its two writing handlers keep: `books` and `finishes` say so of each, and are what its user has to prove. The second gives it the workshop's rule, and the two theorems about the handlers. For [a second rule](#a-second-rule) you need only the like of that one, and don't go over the routes again.

`Http.Routes.everyHandler` is the law of whole services. It wants, in this order:

1. **The routes and the request.** `_` finds the routes inside `respond`.
2. **What is to be proved**, with the routes' answer left open: the theorem's own statement, and `answer ()` where it has `respond request`.
3. **A proof for every refusal**, `(error => before)`. A refusal has done nothing to the shop. That is the library's 404 and 405, and every address, query or body that a route can't read.
4. **One proof for each route**, in the list's order, then `()`. For a `Route.on` it is `Route.handles` with a proof about its handler, as it is for a `Route.serving` ([below](#routes-made-from-endpoints)), and for a `Route.fixed` it is `Route.fixedHandles`. After `|> .answers "text/csv"` the route has `Route.answersHandles (Route.handles …)`. A route that only reads has `before`, or `(listedReads day).keeps before` ([below](#handlers-of-other-shapes)).

Add a route that marks a job done without charging, and `everyRequest` stops compiling. The proofs go by place. With one left out, or one too many, the error says how many there are and how many the routes take, and lists the routes. If you write `before` for the new route, the error is at that `before`, and shows the write that its handler makes. The new route is a third that writes, so it needs a third fact beside `books` and `finishes`, and then every rule has to have a proof for it.

(The law under this one is `Http.Routes.everyRespond`, of [chapter 13](13-a-service-that-remembers.md). It asks for more: a proof for the 404, one for the 405, and for each route one about its refusals. Use it for a property that a refusal could break.)

## Many requests at once

So far the others were assumed to keep the rule. They are requests too, so the assumption can go:

<!-- snippet: workshop.sw#every-mixture -->
```stitchwort
--| However many requests come, and however the things they do to the
--| database fall between one another, every finished job has its charge.
theorem everyMixtureKeepsCharged ∀ (shop: Shop) (turns: List (Sql.Turn Request)) (before: shop.Charged):
    (Sql.mixed (request => Sql.outcome (() => respond request)) shop turns).now.Charged :=
  Sql.everyMixtureKeeps Shop.Charged _ shop turns (request way now => everyRequestKeepsCharged now way request) before
```

`turns` is a list of what happens next: a request arrives, or one of those not finished does its next statement or transaction, or one stops and is never finished. `Sql.mixed` plays them on the model, and the law `Sql.everyMixtureKeeps` needs only the theorem about one request.

For a rule that two requests at one moment break as soon as a transaction is forgotten, see [Two doctors on call](#two-doctors-on-call).

## An empty shop

Both theorems begin with a shop that keeps the rule. So there must be one:

<!-- snippet: workshop.sw#empty -->
```stitchwort
--| A shop with no jobs has no finished job without a charge.
theorem emptyCharged: ({ jobs = [], charges = [] }: Shop).Charged := (j none => Void.impossible none)
```

Always prove this too. If a rule contradicts itself, no shop keeps it, and every theorem of the form "if the rule held before" can be proved and says nothing.

## The rows that are there

"If the rule held before" is a condition, and nothing has checked it of your database. If one old row breaks the rule, the program still checks, every theorem is still true, and the service starts. The theorems then promise nothing about that shop, neither of its old rows nor of the new ones. So when a rule is new and the database has rows, there are two things to do.

**In the migration, make the rule true of the old rows.** Say that the workshop had taken jobs for a year before it had charges. The migration that makes the table then has to charge for the jobs already finished:

```sql
create table charges (
  job bigint primary key references jobs (id),
  pence bigint not null
);

-- Nobody wrote down what the jobs finished until now cost.
insert into charges (job, pence) select id, 0 from jobs where done;
```

What to write for them is yours to decide. If shelves get a limit, for instance, one default for all is wrong for a shelf that holds more already: give each old shelf the larger of the default and what it holds. Or the old rows may stay as they are, and the rule makes [an exception of them](#old-rows-that-may-stay-as-they-are).

**In `main`, ask before serving.** Chapter 14's `uncharged` finds the finished jobs with no charge, and its [`main`](14-a-service-with-a-database.md#running-it) has this line before `Http.serveWith`:

```stitchwort
if uncharged.any.fetch then Fail.fail "a finished job has no charge: put that right first"
```

If the rule is about two rows at a time, `main` asks [a question for each row](#a-question-about-pairs-of-rows). On a database with such a job the service doesn't start:

```sh
$ WORKSHOP_DB_USER=workshop stitchwort run workshop.sw
error: a finished job has no charge: put that right first
```

A query can ask the wrong thing. This theorem says that it asks the right one: if the answer is no, the rule holds.

<!-- snippet: workshop.sw#at-start -->
```stitchwort
--| What `main` asks before it serves is the right question: with no finished
--| job left uncharged, the rule holds.
theorem chargedAtStart ∀ (shop: Shop) (none: uncharged.any.value shop = False): shop.Charged := job there wasDone =>
  match found: shop.charges.any (Shop.chargeOf.fromTarget.matches job) with
    | True =>
      match (List.anyReads shop.charges _).forward found with
        | (charge, inCharges, its) => (charge, inCharges, Sql.matchesSound .id .job job charge its)
    | False => Void.impossible (uncharged.notAny none there (Sql.isFinds .done job wasDone, (rewrite found), ()))
```

`notAny` is explained [below](#kept-by-looking-first). `chargedAtStart` proves just what `everyMixtureKeepsCharged` asks for as `before`, so together they cover the service from its start. Requests may write once the question is answered, and that does no harm, since every handler keeps the rule. An old copy that is still running need not: see [One version of the program](#one-version-of-the-program).

That is the whole proof for the workshop. The rest of the chapter is for a rule or a handler that needs more: read a section when you need it.

## A second rule

The workshop charges for every finished job. Does it charge for nothing else?

<!-- snippet: workshop.sw#second-rule -->
```stitchwort
--| Every charge is for a job that is finished.
def Shop.Fair (shop: Shop): Prop := ∀ (c ∈ shop.charges) => ∃ (j ∈ shop.jobs) => j.id = c.job ∧ j.done = True
```

**State a new rule before you change the program for it.** Nothing asks for a rule that you haven't stated: the changed program checks, its tests pass and the old theorems hold. So as soon as the model can say the rule, write its theorem for the service with `?` as the proof. Every `check` then shows it as an open goal until it is proved, and `check --strict` fails.

Steps 2 and 3 are done again for the new rule, as each write and each handler that writes may break it. [workshop.sw](examples/workshop.sw) has them: `finishFair` and `bookFair`, `finishedFair` and `bookedFair`. `finishedFair` has to know that the job it charges for is there, which is [what a read found](#what-a-read-found). The service costs no more than this:

<!-- snippet: workshop.sw#second-rule-kept -->
```stitchwort
--| Whatever is asked, every charge is still for a finished job.
theorem everyRequestKeepsFair ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Fair):
    Sql.keeps Shop.Fair shop way (Sql.outcome (() => respond request)) :=
  everyRequest shop way request before
    (books := booking => bookedFair shop way booking before)
    (finishes := id bill => finishedFair shop way id bill before)
```

**With many writing routes**, put their facts in a record, with a field for each, and give `everyRequest` that one argument in place of `books`, `finishes` and the rest. Each rule is then proved by a record, whose fields say which handler each proof is for.

**A rule about what was asked.** "Job 7 stays unfinished until somebody asks to finish it" depends on the request, and `finishes` says nothing of where its `id` came from. `Route.handlesRead` in place of `Route.handles` does: its proof is also given that the route's path read the value from this request. So for a service with a name for that path, `Paths.finish`, let the fact have it as a condition:

```stitchwort
(finishes: ∀ (id: Nat) (bill: Bill) => Paths.finish.read request request.path = Fits ((id, bill), [])
  → Sql.keeps rule shop way (Sql.outcome (() => finished id bill)))
```

The line for the route becomes `Route.handlesRead ((id, bill) read => finishes id bill read)`, and a rule that doesn't care ignores what it is told: `(finishes := id bill _ => …)`. The theorem's own condition is then that the request isn't that one, `∀ (bill: Bill) => Paths.finish.read request request.path ≠ Fits ((7, bill), [])`.

## What you may take for granted

The proof knows what your rule says of the shop, and no more. If it needs another fact, put that fact in the rule, before you prove a handler.

**What a table declares** is ready made. `Jobs.table.Enforced shop` says that no two jobs have the same number, that every job keeps the table's own rules (`.withCheck`, [chapter 14](14-a-service-with-a-database.md#a-rule-about-one-row)), and that what a job refers to is there (`.refersBy`). Put it in your rule for each table you need it of, joined with `∧`. For a rule made only of these, one line for each table that the service writes proves that every saved write of it keeps the rule ([examples/hall.sw](examples/hall.sw)):

<!-- snippet: hall.sw#check-laws -->
```stitchwort
--| Every saved write of the bookings keeps what their table declares.
theorem bookingsKeep: Bookings.table.Keeps Bookings.table.Enforced := _ _ _ _ => auto

theorem movedSound ∀ (hall after: Hall) (id starts: Nat) (before: Bookings.table.Enforced hall)
    (done: (startAt id starts).apply hall = Ok after):
    Bookings.table.Enforced after :=
  bookingsKeep.set before done

--| What the table's rule says of one booking.
theorem inOrder ∀ (hall: Hall) (booking: Booking) (sound: Bookings.table.Enforced hall)
    (there: booking ∈ hall.bookings):
    (booking.starts < booking.ends) = True :=
  Bookings.table.rowKeeps "ends_after_start" sound.checked there
```

`auto` proves the line for a rule made of `Enforced`, whatever tables it names. The write's theorem is then a word: the write's own name, `.add before done` for an add and here `.set before done`. If `auto` can't, look at the reference it names: the table pointed at must say so too, with `.referredToBy`.

To use such a fact, take its part and ask:

| To know that | Write |
|---|---|
| two jobs with one number are one job | `Jobs.table.sameRow .id sound.keyed inA inB same byComputing byComputing` |
| a line's order is there | `Lines.table.pointsAt Shop.orderOf .order .id sound.linked there` |
| a booking keeps the table's rule | `Bookings.table.rowKeeps "ends_after_start" sound.checked there` |

[sql-enforced.sw](../../examples/accept/sql-enforced.sw) has every kind of write and each of these, and `pointsAtSome` for a reference that may be null. For two columns that are unique together there is `sameRowAll`. A row read twice by its key is the same row, if nothing was written to its table in between. Below `match found:` of the first read, `rewrite Sql.Table.readAgain keyed found then …` puts what it found in place of the second ([sql-read-again.sw](../../examples/accept/sql-read-again.sw), which also has the fact given to `cases`). It is written the same for a read by a `.withUnique` column, or by all the columns of a `.withUniqueAll` ([sql-read-again-unique.sw](../../examples/accept/sql-read-again-unique.sw)).

`pointsAt` wants one type for the column and the key. If the column has [a type of its own](14-a-service-with-a-database.md#two-numbers-that-could-change-places) and the key is a `Nat`, use `pointsAtRow`, and say in a line what the link compares ([examples/two-ids.sw](examples/two-ids.sw)):

<!-- snippet: two-ids.sw#proof -->
```stitchwort
theorem goesWith ∀ (task: Task) (job: Job): Shop.taskJob.toTarget.matches task job = (JobId job.id == task.job) := cases

--| Every task's job is there.
theorem jobThere ∀ (shop: Shop) (task: Task) (sound: Tasks.table.Enforced shop)
    (there: task ∈ shop.tasks):
    ∃ (job ∈ shop.jobs) => JobId job.id = task.job :=
  let (job, inJobs, matches) := Tasks.table.pointsAtRow Shop.taskJob sound.linked there byComputing
  (job, inJobs, DecEq.sound (rewrite <- goesWith task job then matches))
```

A rule that is a record can have just one of the parts as a field, `keyed: Jobs.table.Keyed shop`, as `Tallied` has [below](#two-reads-and-a-write-between-them). After a write, `Sql.Table.addKeyed done` or `Sql.Table.setKeyed done` proves it. Give such a record to `Sql.keeps` as `(shop => Sound shop)`, `Sound` being its name.

## What a read found

Often the proof must know what row the handler has: that it is in the table, and has the number asked for. For a read by one column (`.whereIs`), `firstWhereIs` says both. Put it in a theorem of its own, and use the theorem in the handler's proof:

<!-- snippet: workshop.sw#found -->
```stitchwort
--| The job that `jobById` finds is one of the shop's, and has that number.
theorem jobFound ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (job: Job)
    (found: (jobById id).first.means way shop = Some job):
    job ∈ shop.jobs ∧ job.id = id :=
  Jobs.table.all.firstWhereIs .id id way shop job found
```

For all the rows of a read, `readWhereIs` says it of each. With another test than `.whereIs` it takes two steps more: from the read to the query's rows, and from those to the table's. This one is about `under`, chapter 14's query for the charges under a sum:

<!-- snippet: workshop.sw@underFound -->
```stitchwort
theorem underFound ∀ (shop: Shop) (way: Sql.Way) (pence: Nat) (charge: Charge)
    (found: charge ∈ (under pence).reading.means way shop):
    charge ∈ shop.charges ∧ charge.pence < pence :=
  let among := (under pence).allowedFrom shop _ ((under pence).fetchAllowed way shop) charge found
  let (there, isUnder) := Charges.table.all.whereSound ((Sql.lessThan pence).on .pence) shop charge among
  (there, rewrite Sql.lessThanHoldsNat .pence pence charge at isUnder then isUnder)
```

Each test has a law of its own, here `Sql.lessThanHoldsNat`.

This matters when a query is wrong. In a table with two columns of numbers, a query can compare the wrong one and still have the right type. A theorem like these then fails within seconds. The message names the two columns and shows a small database for which the theorem is false, whether it is about `.first` or about all the rows. With the same lines inside the handler's proof, the check can take minutes, and the message has no example.

## Two reads, and a write between them

`way` holds two lists of choices: the orders of the reads' rows, and the numbers that adds make. Each read and each add uses up one, so what comes after is answered from what is left:

| After | the next is answered |
|---|---|
| a read (any `fetch`, of a single value too) | `way.asked` |
| an add, saved or refused | `way.next` |
| a `set`, `change`, `delete` or `insert` | `way`, as before |

An add doesn't look at the orders, so for a first add plain `way` will do, however many reads came before it.

This matters as soon as a handler reads twice. The stockroom of [examples/stockroom.sw](examples/stockroom.sw) records a delivery, and adds its pieces to what the room has. Its rule is that the pieces in the rooms are the pieces delivered:

<!-- snippet: stockroom.sw@Tallied,delivered -->
```stitchwort
type Tallied (firm: Firm): Prop = {
  tally: firm.stock.sumBy .pieces = firm.deliveries.sumBy .pieces,
  rows: Stocks.table.Keyed firm
}

def delivered (item room pieces: Nat): {Sql Firm, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some _ := (roomById room).first.fetch else Http.refuse Status.notFound "no_such_room" "no room has that number"
    match (record item pieces).save with
      | Err _ => Http.refuse Status.conflict "not_recorded" "the delivery could not be recorded"
      | Ok _ =>
        match (stockOf item room).first.fetch with
          | None => answered (newStock item room pieces).save
          | Some row => answered (recount row.id (row.pieces + pieces)).save)
```

(`answered` makes a 204 of a write that was saved and a 409 of one that wasn't.) It reads the room, adds the delivery, and then reads the stock. So the second read is answered `way.asked.next`: one read and one add came before it.

<!-- snippet: stockroom.sw#delivered-keeps -->
```stitchwort
theorem deliveredKeeps ∀ (firm: Firm) (way: Sql.Way) (item room pieces: Nat)
    (before: Tallied firm):
    Sql.keeps (firm => Tallied firm) firm way (Sql.outcome (() => delivered item room pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (roomById room).first.means way firm with
      | None => before
      | Some _ =>
        match ran: (record item pieces).onModel way.asked firm with
          | Err _ => before
          | Ok (id, noted) =>
            let recorded := Sql.Add.onModelSaved (record item pieces) way.asked firm noted id ran
            match found: (stockOf item room).first.means way.asked.next noted with
              | None =>
                match made: (newStock item room pieces).onModel way.asked.next.asked noted with
                  | Err _ => before
                  | Ok (key, after) =>
                    newStockTallied firm noted after item room pieces id key before recorded
                      (Sql.Add.onModelSaved _ _ noted after key made)
              | Some row =>
                match saved: (recount row.id (row.pieces + pieces)).apply noted with
                  | Err _ => before
                  | Ok after => recountTallied firm noted after _ item room pieces id row before recorded found saved
```

`newStockTallied` and `recountTallied` are theorems about the writes, as before.

If you gave the wrong `way`, `?` in both arms shows it, and the long goal says which `way` the read wants, in front of `.arrange`: `{ way | orders = way.orders.drop 1, numbers = way.numbers.drop 1 }.arrange`. One order dropped is one `.asked`, and one number dropped is one `.next`. If that part is cut short, or says only `inside.world.way`, look further down, in the record that begins `world = { now = …`: a `way = way.asked` there is the one.

## An order and its lines

A handler that saves an order, and then a line for each thing asked for, writes in a loop. Nobody knows how many times it goes round, so the proof can't follow it add by add. It takes the loop at one go. The example is [sql-keeps-list.sw](../../examples/accept/sql-keeps-list.sw):

<!-- snippet: ../../../examples/accept/sql-keeps-list.sw@newOrder,lineOf,newLine,placed,Shop.Linked -->
```stitchwort
def newOrder (customer: Text): Sql.Add Shop := Orders.table.add (id => { id, customer })

def lineOf (order: Nat) (asked: Asked) (id: Nat): Line := { id, order, item = asked.item, count = asked.count }

def newLine (order: Nat) (asked: Asked): Sql.Add Shop := Lines.table.add (lineOf order asked)

def placed (customer: Text) (asked: List Asked): {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() =>
  match (newOrder customer).save with
    | Err _ => Throw.throw "the order could not be saved"
    | Ok order =>
      asked.forEach (one =>
        match (newLine order one).save with
          | Err _ => Throw.throw "a line could not be saved"
          | Ok _ => ())
      order)

def Shop.Linked (shop: Shop): Prop := ∀ (line ∈ shop.lines) => ∃ (order ∈ shop.orders) => order.id = line.order
```

The rule is that every line belongs to an order. `lineOf` is the row for one thing asked for, given the two numbers. Write it as a function of its own: the proof has to name the same row, and can then use the same name. If the two rows are not the same, the message says in which field they differ, and how.

**The writes.** The rule is what the lines' foreign key says, so every write of either table keeps it, in a loop or not:

<!-- snippet: ../../../examples/accept/sql-keeps-list.sw@linked,ordersKeep,linesKeep -->
```stitchwort
theorem linked ∀ (shop: Shop) (lines: Lines.table.Linked shop): shop.Linked := line member =>
  Lines.table.pointsAt Shop.orderOf .order .id lines member

theorem ordersKeep: Orders.table.Keeps Shop.Linked := _ _ _ _ => linked _ auto

theorem linesKeep: Lines.table.Keeps Shop.Linked := _ _ _ _ => linked _ auto
```

`Linked` is the part of `Enforced` about references, and `auto` finds it among what the write tested.

**The handler.** It begins like the others. After the order's add comes the law for a loop of adds, `forEachAdded`:

<!-- snippet: ../../../examples/accept/sql-keeps-list.sw@placedKeeps -->
```stitchwort
theorem placedKeeps ∀ (shop: Shop) (way: Sql.Way) (customer: Text) (asked: List Asked) (before: shop.Linked):
    Sql.keepsAnswering Shop.Linked (Placed asked) shop way (Sql.outcome (() => placed customer asked)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match ran: (newOrder customer).onModel way shop with
      | Err _ => (before, Trivial)
      | Ok (order, middle) =>
        let saved := Sql.Add.onModelSaved (newOrder customer) way shop middle order ran
        Lines.table.forEachAdded .id
          (lineOf order) _
          (one now way rest goesOn =>
            match ran: (newLine order one).onModel way now with
              | Err _ => (before, Trivial)
              | Ok (id, next) => goesOn id next ran)
          asked
          middle
          way.next
          (_ => order)
          (keys after later allowed added =>
            (
              linesKeep.addEach (ordersKeep.add before saved) allowed,
              placedLines shop middle after customer order asked keys before saved added
            ))
```

Each arm is a pair, because this theorem promises something [about the answer](#about-the-answer) too: that the order has the lines asked for and no other. For the rule alone, leave out the right half of each pair. What `forEachAdded` is given, in order:

1. **The column the database numbers, and the row** for one thing asked for, `lineOf order`. Then `_`, for the turn as the handler writes it.
2. **One turn.** `now` is the shop as the turns before left it. If the line is refused, the whole transaction is undone, so the proof is the one for the shop at the start. If it is saved, `goesOn` is the rest, and wants to know that it was. Here that is `ran`.
3. **The list, the shop and the `way`** that the loop begins with. One add came before it, so that is `way.next`.
4. **What the handler does after the loop.** Here it answers `order`.
5. **The end**, where all the lines were saved: `allowed` says so, and `linesKeep.addEach` asks for it.

`added` is for a rule that no table declares. It is a record, whose field `left` says what `after` is: `middle`, with the new lines in front of the old ones. `many` says that there are as many numbers as lines, `distinct` that no two are alike, and `unused` that no line had one of them before. `Sql.Table.addedEvery` then proves something of every line from the old ones and the new, as `addedKeeps` does in the same file.

If the loop answers something, such as the lines' numbers, the law is `Sql.Within.mapAdds`. If the handler reads before it writes, begin with those reads, as in the section before: a test on what they found is one more `match` round all this.

## Kept by looking first

Many rules of this kind are kept by a handler that asks whether anything is in the way, and writes if the answer is no. Say that no bicycle may have two jobs waiting:

<!-- snippet: workshop.sw#look-first -->
```stitchwort
--| The jobs of a bicycle that aren't done.
def waitingFor (bike: Text): Sql.Query Shop Job := Jobs.table.all |> .whereIs .bike bike |> .whereIs .done False

--| Books a bicycle in, unless it is in already.
def bookedOnce (booking: Booking): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    if (waitingFor booking.bike).any.fetch then Http.refuse Status.conflict "already_in" "that bicycle is here already"
    booked booking)

--| No bicycle has two jobs waiting.
def Shop.Once (shop: Shop): Prop := ∀ (a b ∈ shop.jobs) => a.done = False → b.done = False → a.bike = b.bike → a = b
```

The proof needs what the answer no says of the table, and `notAny` gives it: no row passes all the tests of the query. It takes the answer, that the job is in the table, and a proof for each `.where`, in order, with `()` to end them. Together they are impossible.

<!-- snippet: workshop.sw#look-first-keeps -->
```stitchwort
--| Booking keeps the rule when the query found no job waiting.
theorem bookOnce ∀ (shop after: Shop) (bike owner: Text) (id: Nat) (before: shop.Once)
    (none: (waitingFor bike).any.value shop = False) (done: (book bike owner).Allows shop (Ok (id, after))):
    after.Once :=
  let free: ∀ (job ∈ shop.jobs) => job.done = False → job.bike ≠ bike := job member open same =>
    (waitingFor bike).notAny none member (Sql.isFinds .bike job same, Sql.isFinds .done job open, ())
  rewrite (book bike owner).savedIs shop id after done then
    (a inA b inB openA openB same =>
      match inA, inB with
        | Inl isA, Inl isB => rewrite <- isA, <- isB
        | Inl isNew, Inr old => Void.impossible (free b old openB (rewrite <- isNew at same then same.flipped))
        | Inr old, Inl isNew => Void.impossible (free a old openA (rewrite <- isNew at same then same))
        | Inr oldA, Inr oldB => before a oldA b oldB openA openB same)

theorem bookedOnceKeeps ∀ (shop: Shop) (way: Sql.Way) (booking: Booking) (before: shop.Once):
    Sql.keeps Shop.Once shop way (Sql.outcome (() => bookedOnce booking)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match none: (waitingFor booking.bike).any.value shop with
      | True => before
      | False =>
        match ran: (book booking.bike booking.owner).onModel way shop with
          | Ok (id, after) =>
            bookOnce shop after booking.bike booking.owner id before none (Sql.Add.onModelSaved _ way shop after id ran)
          | Err clash => before
```

`Sql.isFinds` is the proof for a `.whereIs`, and `Sql.isNullFinds` for a `Sql.isNull`. For a comparison, rewrite with its law, such as `Sql.atMostHoldsNat` or `Sql.atMostHoldsDate`: [sql-none-found.sw](../../examples/accept/sql-none-found.sw) does it for days that may not overlap. With one proof missing the error lists the tests. A handler that fetched the rows, or the first of them, has `fetchNone` and `firstNone`, and gives what they say to `noneFound`.

## Old rows that may stay as they are

An office books its meeting rooms with a service that lets no two bookings of a room overlap ([examples/meeting-rooms.sw](examples/meeting-rooms.sw)). Now it wants a quarter of an hour for cleaning round each booking. Many old bookings touch, and nobody wants to move them.

So the rows get a column that says whether the new rule is for them. It is false for the old ones, and true for each one written from now on:

```sql
alter table bookings add column cleaned boolean not null default false;
alter table bookings alter column cleaned drop default;
```

The rule reads the column. Here each booking has a gap of its own, and an old one's is nothing:

<!-- snippet: meeting-rooms.sw@cleaning,Booking.gap,near,Office.Apart -->
```stitchwort
def cleaning: Duration := Duration.ofMinutes 15

def Booking.gap (booking: Booking): Duration := if booking.cleaned then cleaning else Duration.ofMinutes 0

def near (gap: Duration) (room: Nat) (starts ends: Instant): Sql.Query Office Booking :=
  Bookings.table.all
    |> .whereIs .room room
    |> .where .starts (Sql.lessThan (ends.plus gap))
    |> .where .ends (Sql.moreThan (starts.minus gap))

def Office.Apart (office: Office): Prop :=
  ∀ (one other ∈ office.bookings) => one.room = other.room
    → one.id ≠ other.id
    → other.ends.plus one.gap ≤ one.starts ∨ one.ends.plus one.gap ≤ other.starts
```

Two old bookings may touch, but still not overlap. The rule is about each of the two in turn, so as soon as one of them is new there is a quarter of an hour between them. The handler asks `near cleaning …` before it adds a booking, and the row it adds has `cleaned = True`. The proof is of the kind above, with `notAny`.

**Stop every old copy of the service before the migration runs.** The column has no default at the end, so an old copy can't start beside the new one, and one that is running can't add a booking. But it can still *change* one. We tried it with a service that can also move a booking: the old copy moved an old booking right up to a new one, and answered 204. [One version of the program](#one-version-of-the-program) has the rest.

### A question about pairs of rows

`main` has to ask whether [the rows that are there](#the-rows-that-are-there) keep the rule. This one is about two rows at a time, so ask one question for each row: is another too near?

<!-- snippet: meeting-rooms.sw#question -->
```stitchwort
--| The bookings that this one's gap doesn't leave room for.
def tooNear (booking: Booking): Sql.Query Office Booking :=
  (near booking.gap booking.room booking.starts booking.ends).whereThat ((Sql.is booking.id).on .id).not

--| What breaks a rule, in words: each booking and each person at most once.
def broken (): {Clock, Sql Office, Fail} List Text :=
  let now := Clock.now ()
  let bookings := Bookings.table.all.fetch
  let crowded := bookings.flatMap (booking =>
    if (tooNear booking).any.fetch then ["booking ${booking.id} is too near another"] else [])
  let busy := (bookings.map .person).unique.flatMap (person =>
    if (toCome person now).fetch > most then ["person ${person} has more than 3 to come"] else [])
  [..crowded, ..busy]
```

Before `Http.serveWith`, `main` then has:

```stitchwort
let wrong := broken ()
if !wrong.isEmpty then Fail.fail "put these right first: ${wrong.joinWith "; "}"
```

`broken` goes through the bookings for the first rule, so it names each booking once. For the rule about persons ([below](#a-rule-about-what-is-still-to-come)) it goes through the persons, with `.unique`: in a loop over the bookings, somebody with four to come would be named four times.

<!-- snippet: meeting-rooms.sw#apart-at-start -->
```stitchwort
--| If no booking has another too near, the rooms' rule holds.
theorem apartAtStart ∀ (office: Office)
    (answers: ∀ (booking ∈ office.bookings) => (tooNear booking).any.value office = False):
    office.Apart :=
  one inOne other inOther sameRoom different =>
    clear one.gap one.starts one.ends other (first second =>
      (tooNear one).notAny (answers one inOne) inOther (
        Sql.isFinds .room other sameRoom.flipped,
        first,
        second,
        rewrite Sql.notIsHoldsNat .id one.id other then DecEq.trueOfNe (same => different same.flipped),
        ()
      ))
```

The theorem says that the questions are the right ones: if each booking's answer is no, the rule holds. It says nothing of the loop, nor of what other copies write between one question and the next. The second does no harm once the old copies have stopped, since no handler adds a row that breaks the rule. But if `broken` left out a booking, or took a yes for a no, the theorem would be as true as before. So test it with rows that break the rule:

<!-- snippet: meeting-rooms.sw#question-tests -->
```stitchwort
--| What `main` finds wrong, asked at eight o'clock.
def found (bookings: List Booking): {Fail} List Text :=
  (Sql.onModel { bookings } Kept (() => Clock.fixed (at 8 0) broken)).snd

test "two old bookings may touch, and an old and a new one may not" :=
  found office.bookings == []
    ∧ found (office.bookings.map (booking => { booking | cleaned = booking.id == 2 }))
      == ["booking 2 is too near another"]

test "a person with four bookings to come is named once" :=
  let rooms := [1, 2, 3, 4]
  found (rooms.map (room => { id = room, room, person = 7, starts = at 10 0, ends = at 11 0, cleaned = True }))
    == ["person 7 has more than 3 to come"]
```

## About a sum

The workshop hires a coach now and then, and sells seats on it: no coach may have more seats booked than it has. The handler asks the database for the sum. The rule is about the model, so it adds up a list, with a function that says what one row counts for:

<!-- snippet: ../../../examples/accept/sql-keeps-total.sw@seatsTaken,seatsOn,Roomy,takenIs -->
```stitchwort
def seatsTaken (coach: Nat): Sql.One Depot Int :=
  Bookings.table.all |> .whereIs .coach coach |> .total (Sql.the .seats).sumOrZero

def seatsOn (coach: Nat) (booking: Booking): Nat := if booking.coach == coach then booking.seats else 0

type Roomy (depot: Depot): Prop = {
  room: ∀ (coach ∈ depot.coaches) => depot.bookings.sumBy (seatsOn coach.id) ≤ coach.seats,
  keyed: Coaches.table.Keyed depot
}

theorem takenIs ∀ (coach: Nat) (depot: Depot):
    (seatsTaken coach).value depot = (depot.bookings.sumBy (seatsOn coach)).toInt :=
  Bookings.table.all.sumWhereIs .coach coach .seats depot
```

Write the function so that it gives 0 for the rows of another coach, rather than filtering them out first. `sumWhereIs` then says that the database's sum and the list's are one number. For a count there is `countWhereIs`, where a row counts 1 or 0, and for another condition than `.whereIs` there are `sumWhere` and `countWhere`. `countWhereAll` counts for a query with any number of conditions: `Sql.Query.countWhereAll _ (counts person now) office (booking => cases)` in [examples/meeting-rooms.sw](examples/meeting-rooms.sw) is about two.

What a write does to such a sum is a law too, and `arithmetic` does the rest:

<!-- snippet: ../../../examples/accept/sql-keeps-total.sw@bookRoomy -->
```stitchwort
theorem bookRoomy ∀ (depot after: Depot) (coach: Coach) (number seats id: Nat)
    (before: Roomy depot)
    (there: coach ∈ depot.coaches)
    (its: coach.id = number)
    (free: depot.bookings.sumBy (seatsOn number) + seats ≤ coach.seats)
    (done: (book number seats).Allows depot (Ok (id, after))):
    Roomy after :=
  let coaches: after.coaches = depot.coaches := rewrite (book number seats).savedIs depot id after done
  {
    room = each listed =>
      let member: each ∈ depot.coaches := rewrite <- coaches then listed
      let added := Bookings.table.addSum (seatsOn each.id) done
      match same: number == each.id with
        | True =>
          let isIt: coach = each :=
            Coaches.table.sameRow .id before.keyed there member arithmetic byComputing byComputing
          rewrite <- its, isIt at free then arithmetic
        | False => arithmetic [before.room each member],
    keyed = rewrite (book number seats).savedIs depot id after done then before.keyed
  }
```

`addSum` says that an add puts the new row's part on the sum, and `deleteSumLe` that a delete makes no sum larger, whichever rows go. To know the sum exactly there are `deleteSum`, for a row deleted by its key, `setSum` and `changeSum`, for one changed by its key, and `deleteThatSum`. `setThatSum` and, for a `setExisting`, `setExistingThatSum` are for rows chosen by another field than the key. `othersSum` says that the whole sum is that of the other rows and the part of this one. `setSumSame` is for a `set` of something that isn't counted. Each takes `done`, that the write was saved. The rest of the file is the handler and its proof, where `takenIs` turns the handler's own test into `free`.

## Two doctors on call

At night a hospital needs at least one doctor on call. Alice and Bob both are, and both ask to go off at the same moment. The service counts for Alice: two are on call, so she may go. It counts for Bob: also two. Each then changes only their own row, and nobody is left. This is called *write skew*: two transactions read the same rows, and each writes a different one.

No constraint of a table can say "at least one row", so the handler has to look first ([examples/on-call.sw](examples/on-call.sw)):

<!-- snippet: on-call.sw@leaving,wentOff,Covered -->
```stitchwort
def leaving (id: Nat): {Sql Hospital, Fail, Throw ApiError} Response :=
  let Some doctor := (doctorById id).first.fetch
    else Http.refuse Status.notFound "no_such_doctor" "no doctor has that number"
  if !doctor.oncall then Http.noContent
  else if howMany.fetch < 2 then Http.refuse Status.conflict "last_on_call" "nobody else is on call"
  else
    match (goOff id).save with
      | Ok _ => Http.noContent
      | Err _ => Http.refuse Status.conflict "not_changed" "the doctor could not go off call"

def wentOff (id: Nat): {Sql Hospital, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() => leaving id)

type Covered (hospital: Hospital): Prop = {
  somebody: ∃ (doctor ∈ hospital.doctors) => doctor.oncall = True,
  keyed: Doctors.table.Keyed hospital
}
```

`Covered` is the rule. It has the doctors' numbers in it because of the count: if two rows had Alice's number, her going off could change both.

The theorem about the write says that where two were counted, one is left:

<!-- snippet: on-call.sw@counts,howManyIs,somebodyCounted,goOffCovered -->
```stitchwort
def counts (doctor: Doctor): Nat := if doctor.oncall then 1 else 0

theorem howManyIs ∀ (hospital: Hospital): howMany.value hospital = hospital.doctors.sumBy counts :=
  Doctors.table.all.countWhere ((Sql.is True).on .oncall) .oncall hospital (doctor => cases)

theorem somebodyCounted ∀ (doctors: List Doctor)
    (some: doctors.sumBy counts > 0):
    ∃ (doctor ∈ doctors) => doctor.oncall = True :=
  let (doctor, there, counted) := List.sumByPositive doctors counts some
  (doctor, there, cases)

theorem goOffCovered ∀ (hospital after: Hospital) (doctor: Doctor)
    (before: Covered hospital)
    (there: doctor ∈ hospital.doctors)
    (two: (howMany.value hospital < 2) = False)
    (done: (goOff doctor.id).apply hospital = Ok after):
    Covered after :=
  let changed := Doctors.table.setSum .id counts before.keyed there byComputing byComputing done
  let once: counts doctor ≤ 1 := cases
  { somebody = somebodyCounted after.doctors (arithmetic [howManyIs hospital]), keyed = Sql.Table.setKeyed done }
```

It is a rule [about a sum](#about-a-sum) again. `setSum` says that the sum loses Alice's part and gains her new one. She counted 1 at most, so of two or more at least one is left, and `List.sumByPositive` finds a doctor whom a count above 0 has counted. Going on call needs no count: `Doctors.table.setExistingSome` says that where some row was as the rule asks, some row still is, if the changes undo it for none.

The proofs for the handlers and the service are of the kind shown before. Then comes what the hospital asked for:

<!-- snippet: on-call.sw@alwaysCovered -->
```stitchwort
theorem alwaysCovered ∀ (hospital: Hospital) (turns: List (Sql.Turn Request))
    (before: Covered hospital):
    ∃ (doctor ∈ (Sql.mixed (request => Sql.outcome (() => respond request)) hospital turns).now.doctors) =>
      doctor.oncall = True :=
  Sql.everyMixtureKeeps
    (hospital => Covered hospital) _
    hospital
    turns
    (request way now => everyRequestKeeps now way request)
    before
    |> .somebody
```

If somebody is on call at the start (and no two doctors have one number, which the table's key sees to), somebody is on call after any requests, of any number, in any order, with their steps mixed in any way. `tonightCovered`, in the same file, shows a hospital to start from. The theorem doesn't say that a doctor who may go off is let go: a service that refuses everybody would keep the rule too. For that there are the file's tests.

**Without the transaction.** `leaving` by itself does all that `wentOff` does, but in three steps with gaps between them. A list of turns can play the bad night:

<!-- snippet: on-call.sw#skew -->
```stitchwort
--| Alice and Bob ask at one moment, and there is no transaction round what
--| `leaving` does: each looks, each counts two, and each goes off.
def skew: List (Sql.Turn Nat) := [
  Arrives 1 Kept,
  Arrives 2 Kept,
  GoesOn 0, -- Alice is on call
  GoesOn 1, -- Bob is on call
  GoesOn 0, -- for Alice, two are on call
  GoesOn 1, -- for Bob, two are on call
  GoesOn 0, -- Alice goes off
  GoesOn 0 -- Bob goes off: his is the one request left
]

def skewed: Sql.Mixture Nat Hospital (Result (Result Response ApiError) Text) :=
  Sql.mixed (id => Sql.outcome (() => leaving id)) tonight skew

test "without the transaction both go off, and nobody is on call" :=
  skewed.now.doctors.filter .oncall == []
    ∧ skewed.answered.map .answer == [Ok (Ok Http.noContent), Ok (Ok Http.noContent)]
```

Two things warn you. `check` does, with no theorem written, once no `wentOff` puts a transaction round `leaving`:

<!-- output: check on-call-apart.sw -->
```
[L-SPLIT-TRANSACTION] Warning: `leaving` changes the database because of what it read there, and somebody else may change it in between
    ╭─[ on-call-apart.sw:26:5 ]
    │
 26 │ ╭─▶     match (goOff id).save with
    ┆ ┆
 28 │ ├─▶       | Err _ => Http.refuse Status.conflict "not_changed" "the doctor could not go off call"
    │ │
    │ ╰─────────────────────────────────────────────────────────────────────────────────────────────────── written here (`Sql.Write.save`): what `Sql.Reading.fetch` found may no longer be so
    │
    │     Note 1: put the read and the write in one `Sql.transaction (() => …)`: then nobody comes between them. If a caller has one already, one here too does no harm
    │
    │     Note 2: if the write is right whatever others did meanwhile, say why: `@[allow "split-transaction"] -- why`
────╯
checked on-call-apart.sw
```

And the proof doesn't fit. Give the proof of `wentOff` to `leaving`, without the two lines that open the transaction, and it is refused after the count: "two things are to be shown here, and this is a proof of the first only". The second is that the rest keeps the rule from any hospital that others may have left meanwhile. That can't be shown, as the count was of the hospital before. `leavingDoesNot`, in on-call.sw, proves that the rule isn't kept, from the turns above.

**What PostgreSQL has to do.** On the model a transaction is one step. That a real one behaves so is trusted, not proved, and it depends on the isolation level:

| Level | Alice and Bob at one moment |
|---|---|
| [Read Committed](https://www.postgresql.org/docs/current/transaction-iso.html#XACT-READ-COMMITTED), PostgreSQL's default | both commit, and nobody is on call |
| [Repeatable Read](https://www.postgresql.org/docs/current/transaction-iso.html#XACT-REPEATABLE-READ) | the same: each sees a stable view, but the views need not fit any order of one after the other |
| [Serializable](https://www.postgresql.org/docs/current/transaction-iso.html#XACT-SERIALIZABLE) | one commits, and the other gets error 40001, "could not serialize access due to read/write dependencies among transactions" |

We saw each of these on PostgreSQL 18, with the two transactions in two `psql` sessions. The transaction alone is therefore not enough in every program. Here it is, because `Sql.overPostgres` asks for Serializable, and on connecting checks that it got it. When PostgreSQL takes a transaction back, `Sql.transaction` runs it again. This time it counts one, and that doctor gets the 409. We also sent both requests at one moment to two copies of this service, 300 times: somebody was always on call. With `leaving` in the route in place of `wentOff`, nobody was after 248 of the 300.

## Where something runs out

The theatre of [Something that runs out](14-a-service-with-a-database.md#something-that-runs-out) must never have more seats sold and held than there are. Its rule counts every hold, run out or not:

<!-- snippet: theatre.sw#rule -->
```stitchwort
--| There are never more seats sold and held than there are. A hold that has
--| run out counts until it is given up, so there is no clock in this.
def Theatre.Fits (theatre: Theatre): Prop := theatre.holds.length ≤ seats

--| Giving up holds leaves no more than there were, whatever the time.
theorem releaseFits ∀ (theatre after: Theatre) (now: Instant) (fits: theatre.Fits)
    (done: (release now).apply theatre = Ok after):
    after.Fits :=
  rewrite (release now).savedIs theatre after done then arithmetic [List.lengthFilterLe theatre.holds _]

--| One more hold fits when the count was below the seats.
theorem holdFits ∀ (theatre after: Theatre) (now: Instant) (id: Nat)
    (free: (holds.value theatre ≥ seats) = False) (done: (hold now).Allows theatre (Ok (id, after))):
    after.Fits :=
  rewrite (hold now).savedIs theatre id after done then arithmetic

--| A sale is a hold as before.
theorem payFits ∀ (theatre after: Theatre) (id: Nat) (fits: theatre.Fits)
    (done: (pay id).apply theatre = Ok after):
    after.Fits :=
  rewrite (pay id).savedIs theatre after done then arithmetic [List.lengthMap theatre.holds _]
```

There is no time in this rule, and that is why it can be proved. A rule such as "sold, or still running now" would need a `now`, and every request has its own. For some rules there is [a way round that](#a-rule-about-what-is-still-to-come).

The handlers follow, as before. This is the booking's:

<!-- snippet: theatre.sw@bookedKeeps -->
```stitchwort
theorem bookedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (fits: theatre.Fits):
    Sql.keeps Theatre.Fits theatre way (Sql.outcomeAt now booked) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match released: (release now).apply theatre with
      | Err clash => fits
      | Ok left =>
        match full: holds.value left ≥ seats with
          | True => fits
          | False =>
            match ran: (hold now).onModel way left with
              | Ok (id, after) => holdFits left after now id full (Sql.Add.onModelSaved _ way left after id ran)
              | Err clash => fits
```

`now` is any time at all, so nothing is assumed of the clocks. In the last step each request comes with a time of its own, and these may be in any order:

<!-- snippet: theatre.sw@everyMixtureFits,neverOversold -->
```stitchwort
theorem everyMixtureFits ∀ (theatre: Theatre) (turns: List (Sql.Turn (Instant, Ask))) (fits: theatre.Fits):
    (Sql.mixed ((now, ask) => Sql.outcomeAt now (() => answer ask)) theatre turns).now.Fits :=
  Sql.everyMixtureKeeps Theatre.Fits _ theatre turns
    ((now, ask) way theatre fits =>
      match ask with
        | Book => bookedKeeps theatre way now fits
        | Pay id => paidKeeps theatre way now id fits)
    fits

theorem neverOversold ∀ (theatre: Theatre) (now: Instant) (fits: theatre.Fits):
    (theatre.holds.filter (takenAt now).holds).length ≤ seats :=
  arithmetic [List.lengthFilterLe theatre.holds _]
```

`neverOversold` is what the theatre wanted to know: whatever time you ask about, the seats sold or still held then are no more than there are.

Where the handler goes on after the transaction, as one does that holds a place and then asks somebody else's API for the payment, the transaction is proved as here and joined to a proof of the rest: [chapter 16](16-somebody-elses-api.md#never-overfull).

### A rule about what is still to come

In the [meeting rooms](#old-rows-that-may-stay-as-they-are) nobody may have more than 3 bookings still to come. This rule can't do without the time, and there is nothing to count in its place: bookings that are over must not count. So the rule is about a moment, `time`:

<!-- snippet: meeting-rooms.sw@counts,Office.Limited,Sound -->
```stitchwort
def counts (person: Nat) (time: Instant) (booking: Booking): Nat :=
  if booking.person == person && time < booking.starts then 1 else 0

def Office.Limited (office: Office) (time: Instant): Prop :=
  ∀ (person: Nat) => office.bookings.sumBy (counts person time) ≤ most

type Sound (time: Instant) (office: Office): Prop = {
  apart: office.Apart,
  limited: office.Limited time
}
```

Each request counts by its own clock, `now`. If `now` is no later than `time`, whatever is to come at `time` was to come at `now` too, so the request counted at least as many. The handler's theorem has that as a condition, `(early: now ≤ time)`. But `Sql.everyMixtureKeeps` takes no condition on the requests. Put it in the type of a request, which then carries its own proof:

<!-- snippet: meeting-rooms.sw@Timely,everyMixtureKeeps -->
```stitchwort
type Timely (time: Instant) = {
  now: Instant,
  request: Request,
  early: now ≤ time
}

theorem everyMixtureKeeps ∀ (time: Instant) (office: Office)
    (turns: List (Sql.Turn (Timely time)))
    (before: Sound time office):
    Sound time (Sql.mixed (asked => Sql.outcomeAt asked.now (() => respond asked.request)) office turns).now :=
  Sql.everyMixtureKeeps
    (office => Sound time office) _
    office
    turns
    (asked way now before => everyRequestKeeps time asked now way before)
    before
```

In words: take any moment that no request's clock is past. At that moment nobody has more than 3 bookings to come, whatever was asked, and in whatever order.

**What it doesn't promise** is anything about a copy whose clock is behind that moment. If a copy is five minutes slow, a booking that began two minutes ago is still to come for it, and by its clock somebody may well have four.

This works because time alone only makes the number smaller, and because a request that adds to it has counted first. In the theatre a payment adds to it without counting: it makes a hold count again that had run out. That is why the theatre counts every hold.

## Handlers of other shapes

**A handler that only reads** keeps every rule. Where it is short, `before` alone is the proof, as in [the service](#the-service): the handler is computed, and the shop left is the one it began with. A handler with a transaction, or with much that depends on what it read, isn't computed so easily. For it there is `Sql.OnlyReads`, which says that every step is a read. Its proof is one line, whatever is read and however the handler branches. This one is a theatre's, which lists a day's shows and the seats free for each:

<!-- snippet: ../../../examples/accept/sql-only-reads.sw@listed,listedReads,listedKeeps -->
```stitchwort
def listed (day: Option Date): {Clock, Sql Theatre, Fail, Throw ApiError} List (Text, Int) :=
  let Some day := day else Http.refuse Status.badRequest "no_day" "say which day, as day=2026-12-24"
  let now := Clock.now ()
  let (shows, held) := Sql.transaction (() => ((showsOn day).fetch, (heldAt now).fetch))
  shows.map (show =>
    let taken := (held.find (.key == show.id)).map .total |> .getOr 0
    (show.title, show.seats.toInt - taken))

theorem listedReads ∀ (day: Option Date): Sql.OnlyReadsWithClock (() => listed day) := rule =>
  cases then Sql.StepsWithClock.transactionThen cases (found => cases)

theorem listedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (day: Option Date)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcomeAt now (() => listed day)) :=
  (listedReads day).keeps before
```

`cases` follows the handler past its reads and into each branch, as far as the transaction. The second `cases` does the same inside the transaction, and the last with what comes after, whatever was `found`. Then `(listedReads day).keeps before` is the proof for any rule, a record or not. Keep `listedReads` a theorem of its own: with the rule in hand, `cases` would take the rule apart too.

The line for your handler depends on its shape:

| The handler | Its line |
|---|---|
| goes on after the transaction | `rule => cases then Sql.StepsWithClock.transactionThen cases (found => cases)` |
| ends with the transaction | `rule => cases then Sql.StepsWithClock.transaction cases` |
| has no transaction | `rule => cases` |
| maps what it read by a function that may fail, `Http.ok (rows.map .view)` | `rule => cases then Sql.StepsWithClock.mapThen (row => cases) (views => cases)` |

For a handler that doesn't read the clock, leave `WithClock` out of all the names. If others in the service do read it, its proof is `.withClock.keeps before`. [sql-only-reads.sw](../../examples/accept/sql-only-reads.sw) has a handler of each kind, and one with two transactions.

If a `rewrite` with `Sql.Closed.aroundIs` ends in `E-REWRITE-BUDGET` in a handler that only reads, this is the way round it.

For a handler that writes, the line can't be proved. The error shows an open part `rule …` of the database as the write leaves it. Prove `Sql.keeps` for your own rule there, as in [the handlers](#the-handlers).

**With a loop** `before` is not enough, since nobody knows how many queries there will be. `Sql.Steps` says that each operation by itself keeps the rule, as every read does, and its laws take a loop at one go:

<!-- snippet: ../../../examples/accept/sql-keeps-loop.sw@listing,listingKeeps -->
```stitchwort
def listing: {Sql Shop, Fail, Throw Text} List Text :=
  Sql.transaction (() => Jobs.table.all.fetch.flatMap (job => (partsOf job.id).fetch.map .name))

theorem listingKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => listing)) :=
  Sql.Steps.keeps (Sql.Steps.transaction (now way kept => Sql.Steps.flatMap (job now way kept => byComputing))) before
```

The function is about one turn: each read is given a shop that keeps the rule and goes on, and `byComputing` is the end. `flatMapThen` takes a second function, for what the handler does after the loop; `map` and `forEach` have the same two. A loop that writes is proved like this too, if each write keeps the rule in any shop that does. For what follows a part that has a proof of its own, such as an answer after a loop of writes, `Sql.Steps.bind` takes the two proofs. For a handler that reads the clock, write `Sql.StepsWithClock`.

**With no transaction** round a read and a write there is a *gap* between them. Others may change the shop there, so the proof has to go on from any shop that keeps the rule, and not from the one that was read.

Where the write rests on what was read, that often can't be done, and that is how the mistake is found: [sql-keeps-race.sw](../../examples/accept/sql-keeps-race.sw) has a handler that keeps its rule only with its transaction. Where it can, the proof gives a pair at the gap: that the rule holds there, and what happens from any later shop. The gap comes at the handler's *next* use of the database, and not after its last: `(kept, later isKept => …)` stands where the handler goes on to read or write again, and where it only computes and answers, `kept` alone. [sql-keeps.sw](../../examples/accept/sql-keeps.sw) has such a proof. Where the gap is a call to another service, [chapter 16](16-somebody-elses-api.md#a-paid-order-stays-paid) has the law for it, and where a transaction decides before the call, [another](16-somebody-elses-api.md#never-overfull).

**A handler with many outcomes** can be proved without an arm for each. This one checks two things before it writes, so it ends in four ways ([examples/workshop-leaving.sw](examples/workshop-leaving.sw)):

<!-- snippet: workshop-leaving.sw#finished-by -->
```stitchwort
--| Marks a job done, and says who did it.
def signed (job mechanic: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to .done True, Sql.to .mechanic (Some mechanic)] .id (Sql.is job)

def finishedBy (job mechanic: Nat): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    if !(Jobs.table.all |> .whereIs .id job).any.fetch then
      Http.refuse Status.notFound "no_such_job" "no job has that number"
    if !(Mechanics.table.all |> .whereIs .id mechanic).any.fetch then
      Http.refuse Status.notFound "no_such_mechanic" "no mechanic has that number"
    match (signed job mechanic).save with
      | Ok _ => Http.noContent
      | Err _ => Http.refuse Status.conflict "not_signed" "the job could not be signed")
```

The rule is that every finished job says who did it. First comes a theorem about the write, as always. In the handler's proof, name with `let` each thing the handler decides: what its reads found and what its write gave. The two lines that open the transaction aren't needed here: `cases` does that itself.

<!-- snippet: workshop-leaving.sw#outcomes -->
```stitchwort
--| Every finished job says who did it.
def Shop.Signed (shop: Shop): Prop := ∀ (job ∈ shop.jobs) => job.done = True → job.mechanic ≠ None

--| What a saved write means, about the whole shop.
theorem signedKeeps ∀ (shop after: Shop) (job mechanic: Nat) (before: shop.Signed)
    (saved: (signed job mechanic).apply shop = Ok after):
    after.Signed :=
  rewrite (signed job mechanic).savedIs shop after saved then
    (each member wasDone =>
      match List.memMapIf _ _ _ each member with
        | (old, _, Inl (_, same)) => rewrite same then Option.someNotNone _
        | (old, there, Inr (_, same)) => rewrite same then before old there (rewrite <- same then wasDone))

--| The handler ends in four ways, and in each the rule is kept.
theorem finishedByKeeps ∀ (shop: Shop) (way: Sql.Way) (job mechanic: Nat) (before: shop.Signed):
    Sql.keeps Shop.Signed shop way (Sql.outcome (() => finishedBy job mechanic)) :=
  let known := (Jobs.table.all |> .whereIs .id job).any.value shop
  let there := (Mechanics.table.all |> .whereIs .id mechanic).any.value shop
  let saving := (signed job mechanic).apply shop
  cases known, there, saving then byFacts [signedKeeps]
```

`cases known, there, saving` makes one case for each way the handler can end. In each, what the case says is a fact that `byFacts` can use, so `signedKeeps` applies where the write was saved.

Name every deciding value: `cases` then splits nothing else, and that keeps it quick. To see a case that stays open, write `?` in place of `byFacts`.

### Routes made from endpoints

The routes of a service may be made from endpoints, as in [chapter 12](12-write-a-service.md#one-definition-for-both-sides). This one is a shop's. It says where a parcel is, asks the carrier again, and keeps the shop's notes:

<!-- snippet: ../../../examples/accept/http-endpoint-rule.sw@respond -->
```stitchwort
def respond (carrier: Origin) (request: Request): {Client, Clock, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Desk.place placed,
      Route.serving Desk.look (id => looked carrier id),
      Route.serving Desk.note ((parcel, new) => noted parcel new)
    ]
    request
```

The law and its lines are the same: `Route.handles` for each `Route.serving`. One thing is different. The handler gives a value, and the route writes a response from it, so what the route's line has to prove is about `Desk.look.write (looked carrier id)`. For the database that makes no difference, and `mapAnswer` says so:

<!-- snippet: ../../../examples/accept/http-endpoint-rule.sw@everyRequest -->
```stitchwort
theorem everyRequest ∀ [rule: Shop → Prop] (moves: ∀ (id: Nat) (place: Text) => (moving id place).Keeps rule)
    (adds: ∀ (parcel: Nat) (new: NewNote) => (adding parcel new).Keeps rule) (carrier: Origin) (request: Request)
    (shop: Shop) (way: Sql.Way) (now: Instant) (answers: Client.Answers) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => respond carrier request))) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => answer ()))))
    (error => before)
    (
      Route.handles (id =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (placedReads id rule))).keeps before),
      Route.handles (id => (Sql.StepsCalling.mapAnswer (lookedSteps carrier id (moves id))).keeps before),
      Route.handles ((parcel, new) =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (notedSteps parcel new (adds parcel new)))).keeps
            before),
      ()
    )
```

- It is about any rule that the service's two writes keep: `moving` puts a parcel in another place, and `adding` adds a note.
- The handlers are proved apart, each as itself: `lookedSteps` is about `looked carrier id`.
- `mapAnswer` is there for each kind of proof: `Sql.Steps.mapAnswer`, `Sql.StepsWithClock.mapAnswer` and `Sql.StepsCalling.mapAnswer`. For a theorem that says `Sql.keeps`, as this chapter's do, it is `Sql.keepsMapAnswer`, and `Sql.keepsMapAnswerAt` if it is about `Sql.outcomeAt`: `Route.handles (new => Sql.keepsMapAnswer (bookedKeeps shop way new before))`.
- This service calls the carrier, so its theorem has any `answers`, and its handlers are followed with `Sql.StepsCalling`. [Chapter 16](16-somebody-elses-api.md#the-workers-round) explains it, and what `noCallsOrClock` is for.

Then no request loses a note, whatever it is:

<!-- snippet: ../../../examples/accept/http-endpoint-rule.sw@noNoteIsLost -->
```stitchwort
theorem noNoteIsLost ∀ (note: Note) (carrier: Origin) (request: Request) (shop: Shop) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: note ∈ shop.notes):
    Sql.keeps
      (shop => note ∈ shop.notes)
      shop
      way
      (Sql.outcomeAt now (() => Client.given answers (() => respond carrier request))) :=
  everyRequest
    (moves := id place shop after before done => rewrite (moving id place).savedIs shop after done then before)
    (adds := parcel new shop after id before done =>
      rewrite (adding parcel new).savedIs shop id after done then Inr before)
    carrier
    request
    shop
    way
    now
    answers
    before
```

The whole program is [http-endpoint-rule.sw](../../examples/accept/http-endpoint-rule.sw).

## About the answer

A service that refused everyone would keep the rule. To say something of the answer as well, use `Sql.keepsAnswering` in place of `Sql.keeps`. It takes one thing more, what is true of the shop left and the answer together:

<!-- snippet: workshop.sw#answers -->
```stitchwort
--| When finishing is answered with a success, the job has its charge.
theorem finishedAnswers ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (bill: Bill) (before: shop.Charged):
    Sql.keepsAnswering Shop.Charged
      (left answer =>
        match answer with
          | Ok (Ok response) => ∃ (c ∈ left.charges) => c.job = id
          | _ => Unit)
      shop
      way
      (Sql.outcome (() => finished id bill)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (jobById id).first.means way shop with
      | None => (before, byComputing)
      | Some job =>
        match saved: (finish id bill.pence.toNat).apply shop with
          | Ok after => (
            finishCharged shop after id bill.pence.toNat before saved,
            rewrite (finish id bill.pence.toNat).savedIs shop after saved then (_, Inl byComputing, byComputing)
          )
          | Err clash => (before, byComputing)
```

`Ok (Ok response)` is an answer that neither failed nor was refused. The proof is that of `finishedKeeps`, with a pair in each case: the rule, and the promise about the answer.

**Prove only this one.** It says all that `finishedKeeps` says, so in a program of your own leave that out. Where the theorem for the service wants the rule alone, `.keeps` gives it:

```stitchwort
everyRequest shop way request before
  (books := booking => bookedKeeps shop way booking before)
  (finishes := id bill => (finishedAnswers shop way id bill before).keeps)
```

`Sql.everyMixtureAnswers` is the law for all requests at once.

## What a handler leaves alone

Say that a slip in the [meeting rooms](#old-rows-that-may-stay-as-they-are) makes a cancel delete the booking *and every later one*. All that was proved so far still holds. With fewer bookings nothing overlaps and nobody has too many, so the rules alone don't cover it. The same goes for any rule that says what mustn't be there.

So say of the cancel what it leaves. `Sql.keepsAnswering` can do that too, since `office` is the office before and `left` the one after:

<!-- snippet: meeting-rooms.sw#cancel -->
```stitchwort
--| A cancel keeps the rules, and leaves every other booking as it was: none
--| is gone, none is changed and none is new.
theorem cancelLeavesTheRest ∀ (time: Instant) (office: Office) (way: Sql.Way) (id: Nat)
    (before: Sound time office):
    Sql.keepsAnswering
      (office => Sound time office)
      (left _ => ∀ (booking: Booking) => booking.id ≠ id → (booking ∈ left.bookings ↔ booking ∈ office.bookings))
      office
      way
      (Sql.outcome (() => cancelled id)) :=
  match saved: (removing id).apply office with
    | Err _ => (before, booking other => Iff.refl _)
    | Ok after => (
      removingSound time office after id before saved,
      rewrite (removing id).savedIs office after saved then
        (booking other =>
          {
            forward = there => (List.memFilterElim _ _ there).left,
            backward = there =>
              List.memFilterIntro _ _ there (rewrite Sql.isHoldsNat .id id booking then DecEq.trueOfNe other)
          })
    )
```

For every other booking: it is there after the cancel if it was there before, and the other way round. A row is all its columns, so none of them has changed either. With the slip this theorem is refused, and the one about the rules isn't.

This fits a handler with one write, or one transaction. If a handler has two, others may change rows between them, and `left` has their changes in it. Then say it of each write, as in [the writes](#the-writes): `(done: (removing id).apply office = Ok after)`.

The theorem doesn't say that the booking itself is gone. For that there is a test. Give such a test two rows: one that cancels the only booking there is passes with the slip as well.

## What is trusted

`stitchwort audit` lists what a theorem rests on ([chapter 10](10-proofs.md)):

<!-- output: audit workshop.sw --no-search everyRequestKeepsCharged everyMixtureKeepsCharged -->
```
✓ everyRequestKeepsCharged
    rests on the meaning `latest` (workshop.sw:211) gives to the text `latestText`, which nothing checks against the text
✓ everyMixtureKeepsCharged
    rests on the meaning `latest` (workshop.sw:211) gives to the text `latestText`, which nothing checks against the text
audited 2 theorems: 0 failed, 0 with warnings, 2 passed
```

The meaning given to an SQL text is named under each theorem that mentions it: if `latest`'s function and its text disagree, the theorem is about the function. Here that route only reads, so the rule would survive it. An order, condition, read or write that you build by hand from the library's records, instead of with its functions, is named the same way; a table's own definition isn't, and is taken at its word: its name and columns are compared with the database when the service starts, but not what the program calls them. With no names, `audit workshop.sw` goes over every theorem, and adds what `main` can do and which library functions the runtime runs as its own code ([chapter 12](12-write-a-service.md)).

Three more things stand between the theorems and the real service:

- **PostgreSQL does what the model says.** That is tested, by running generated statements on both and comparing, and not proved. That transactions behave as if they ran one at a time is PostgreSQL's own promise ([Transaction Isolation](https://www.postgresql.org/docs/current/transaction-iso.html)). That each request's own fall in the order it did them is our reasoning, for a single server and not for reads sent to a replica.
- **Nobody else writes the tables.** Another program, an older copy of this one ([below](#one-version-of-the-program)), a migration or an `update` typed by hand has to keep the rule as well. A row put in with a number written by hand can also make a later booking `Taken`, which never happens on the model.
- **The library's own functions are used.** In a `Sql.Write` or a `Sql.Reading` put together by hand as a record, or a handler of your own for `Sql`, nothing checks that the SQL does what the model does.

Rows in no order are not among them. PostgreSQL may give the same rows in two orders, even twice in one transaction, and a theorem about every `way` is about all of those. A handler that leans on an order can't be proved, and needs an `orderBy` that ends with the key.

**After a `Fail`.** On the model the database never fails, so these theorems say nothing of a handler that catches a `Fail` outside a transaction and then uses the database again. If you must write one, state its theorem with `Sql.keepsThroughFailures` ([sql-keeps-failures.sw](../../examples/accept/sql-keeps-failures.sw)).

**SQL text.** A handler that fetches a text with no `meaning` can't be proved to keep a rule. What is left to prove is then `Sql.NeedsMeaning "select …"`, which has no proof.

## One version of the program

A theorem is about the program it is in. While two versions run side by side, as [chapter 14](14-a-service-with-a-database.md#when-it-is-in-use) allows, each has its own theorems, and neither says anything of the two together.

Here is how that goes wrong. A service of invoices proves that the payments of an invoice never pass its total. A new version adds credit notes, in a table `credits`, and proves that payments and credits *together* never pass it. An old copy still runs. An invoice of 10,000 gets a credit of 9,000 from the new version, and then a payment of 10,000 from the old one, which counts the payments, finds none, and knows of no credits. Both programs are proved, and the invoice has been settled nearly twice.

The database is no help: a new table is no reason for the old copy to stop. At its start a line names the tables and columns that it doesn't know. So when a release has a new rule, or changes one, ask whether the old version keeps it too. If it doesn't, there are two ways:

- **Stop every old copy** before the migration runs, and start the new version after it. To make sure that none comes back, let the migration do something that an old copy refuses to start beside: a new column that must be given and has no default, on a table that it writes.
- **Do it in two releases.** The first knows the new table and keeps the new rule, but has no route that writes to it. Once every copy is of that release, start the second, which has the route. Beside each other, the first and the second both keep the rule.

## A service that somebody else proved

Say that you take over a proved service and have to change it. `check` names every place that has to answer for your change, and once it is quiet, all that was proved still holds. It doesn't say that your change does what you wanted, nor that the old program did.

**Read the theorems first, and write down what they don't say.** Read the rules and the statements about every request, not the proofs. Then ask of each whether it would hold of a service that

- refuses everything. "Every finished job has its charge" would. Then nothing says that a request which should succeed does.
- gives a handler its arguments in the wrong order.
- does more than it was asked to. "No two bookings overlap" holds if a cancel deletes other people's bookings too ([What a handler leaves alone](#what-a-handler-leaves-alone)).
- does something for no reason. "A product has one open order at most" holds of an order that nobody needed.

What you find belongs on a page beside the rules, for whoever comes next.

**A proof can agree with a slip.** This route takes a job and a mechanic from the body, and gives them to `assigned` the wrong way round ([examples/exchanged.sw](examples/exchanged.sw)):

<!-- snippet: exchanged.sw#route -->
```stitchwort
def assigned (job mechanic: Nat): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Tasks.table.add (id => { id, job, mechanic })).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.conflict "not_assigned" "there is no such job or no such mechanic"

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [Route.on Post (Path.from "tasks" |> .body Assigning) (task => assigned task.mechanic.toNat task.job.toNat)]
    request
```

If only the route is wrong, `check` refuses the proof at the line for that route. But that line lists the arguments too, and here somebody has made it match:

<!-- snippet: exchanged.sw#proof -->
```stitchwort
--| Whichever job and mechanic are given, each task's job and mechanic are there.
theorem assignedKeeps ∀ (shop: Shop) (way: Sql.Way) (job mechanic: Nat) (before: Tasks.table.Enforced shop):
    Sql.keeps Tasks.table.Enforced shop way (Sql.outcome (() => assigned job mechanic)) :=
  match ran: (Tasks.table.add (id => { id, job, mechanic })).onModel way shop with
    | Err _ => before
    | Ok (id, after) => tasksKeep.add before (Sql.Add.onModelSaved _ way shop after id ran)

theorem everyRequestKeeps ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: Tasks.table.Enforced shop):
    Sql.keeps Tasks.table.Enforced shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps Tasks.table.Enforced shop way (Sql.outcome (() => answer ())))
    (error => before)
    (Route.handles (task => assignedKeeps shop way task.mechanic.toNat task.job.toNat before), ())
```

This checks, and the theorems are true. `assignedKeeps` is about *any* job and mechanic, and nothing in it says which number the caller meant. So when a proof refuses your change, find out which side is wrong before you touch the proof. If you meant to change what the handler does, the proof has to follow. If you made a slip, the proof is right. Take most care with a line that lists arguments.

A test finds the slip, if its numbers differ:

<!-- snippet: exchanged.sw#tests -->
```stitchwort
def shop: Shop := {
  jobs = [{ id = 1, bike = "tandem" }, { id = 2, bike = "trike" }],
  mechanics = [{ id = 1, name = "mo" }, { id = 2, name = "sam" }],
  tasks = []
}

--| The job and the mechanic of each task, after one is asked for.
def tasksAfter (job mechanic: Nat): List (Nat, Nat) :=
  let ask := Http.Test.postText "/tasks" "{\"job\":${job},\"mechanic\":${mechanic}}"
  let (after, _) := Sql.onModel shop Kept (() => (Http.answer respond ask).status.code)
  after.tasks.map (task => (task.job, task.mechanic))

test "with one number for both, nothing shows" := tasksAfter (job := 1) (mechanic := 1) == [(1, 1)]
test "with two, the slip does: this is mechanic 1 on job 2" := tasksAfter (job := 1) (mechanic := 2) == [(2, 1)]
```

The second test states what the program does, which is wrong; a test of what it should do, `== [(1, 2)]`, fails. Write one such test for each route that takes more than one number. Two more things help. Numbers of different things can have [types of their own](14-a-service-with-a-database.md#two-numbers-that-could-change-places), and then neither the route nor the proof compiles. And a handler that takes the whole body, as the workshop's `booked` does, leaves no list of arguments in the route or in the proof's line for it.

**In a review, compare the statements.** `check` has read the proofs. What it can't judge is whether a statement still says what it should, so look in the diff for these:

- a `theorem` whose statement changed, above all one with a new condition;
- a `def` or a `type` that a rule is made of;
- a line in a proof that lists a route's arguments.

A rule can also come to mean less with no word of it changed. "No shelf holds more than its limit" was a promise while nobody could change a limit. Once a new route sets it, the rule is about the last limit that somebody set. So ask of each new route which words of the old rules it can change.

If your change is to bring something new, [state it as a rule first](#a-second-rule), and see to [the rows that are there](#the-rows-that-are-there).
