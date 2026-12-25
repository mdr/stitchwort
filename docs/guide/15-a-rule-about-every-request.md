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
4. **One for the service**, with a line for each route.
5. **One for any number of requests at once**, a line long.
6. **One that an empty shop keeps the rule**, so that the others aren't about nothing.

The next five sections do steps 2 to 6 for the workshop.

Keep to a theorem for each handler. A mistake is then shown at the handler it is in, and mostly in seconds. In one big proof the check can take minutes to reach it. While you work on one theorem, `stitchwort check --only finishedAnswers workshop.sw` checks that one. In a project, give the theorem's full name and no file.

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

`Sql.keeps Shop.Charged shop way body` says that `body`, begun in `shop`, keeps the rule while others use the database too. `way` stands for what the database is free to choose, as in chapter 14's tests, but here it is any way at all. `Sql.outcome` turns a refusal and a failure of the handler into values, so that what is left uses only the database.

Each proof follows its handler, with a `match` on what each step was answered:

| The handler's step | In the proof, `match` on |
|---|---|
| `query.first.fetch` | `query.first.means way shop` |
| `query.fetch`, all the rows | `query.reading.means way shop` |
| `query.any.fetch` | `query.any.value shop` |
| the `fetch` of a total | its `.value shop` |
| `write.save` | `write.apply shop` |
| `add.save` | `add.onModel way shop` |

After the first read, or after an add, `way` needs a word more: see [Two reads, and a write between them](#two-reads-and-a-write-between-them).

`booked` splits on what the add was answered, and `Sql.Add.onModelSaved` turns a saved one into what `bookCharged` asks. `finished` has a transaction, which the proof opens with the two lines about `Sql.Closed.aroundIs`. They are the same in every such proof. Then it splits on the row found and on the write. Where nothing was written the shop is as it was, which is `before`.

A handler that answers one clash differently, as chapter 14's `hired` does, needs an arm for each here too: `Err (Taken _) => before`, then `Err _ => before`.

**Write it a step at a time.** Put `?` in both arms of the newest `match`, check, and only then fill them in. The check takes a second or two and shows both goals. If the `match` is right, each goal has gone on to what the handler does in that arm. If it is wrong, both are the same long goal, still waiting for the read: the `match` split on something the handler doesn't do there.

With the arms filled in, such a mistake is first shown at the end of the last arm, and `check` may go on for minutes trying other ways to accept the proof. You need not wait: stop it, and go back to `?` in the arms.

**A handler that reads the clock** is given a time: write `Sql.outcomeAt now (() => …)`, which stops the clock at `now`. If one handler of a service reads it, the theorem for the service is about `outcomeAt`. A theorem about another handler can stay as it is: `Sql.keepsWithClock (bookedKeeps shop way booking before)` is the same fact with `outcomeAt`.

**A handler that makes a token** performs `Entropy`, and no law here reads through that. Give what comes after it a name, with the token as an argument, and prove it for every token. In [chapter 14's sign-up](14-a-service-with-a-database.md#signing-in) that is `signUpWith`:

<!-- snippet: signing-in.sw#sign-up-keeps -->
```stitchwort
--| Signing up keeps the rule, whatever the token and its hash.
theorem signUpKeeps ∀ (shop: Shop) (way: Sql.Way) (token hash: Text) (new: NewOwner) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcome [r := ApiError] (() => signUpWith token hash new)) :=
  match ran: (newOwner new.name hash).onModel way shop with
    | Err _ => before
    | Ok (id, after) => newOwnerHomed shop after new.name hash id before (Sql.Add.onModelSaved _ way shop after id ran)
```

The hash is an argument too, and has to be: with `Crypto.sha256Hex token` written in the handler, the proof would work SHA-256 out and stop with `E-RESOURCE`. `Sql.outcome` takes `[r := ApiError]` here because this handler refuses nothing, so nothing else says what a refusal would be. For the theorem about the whole service, let `respond` take the token as an argument, and let `main` give it a new one for each request: `(request => respond (newToken ()) request)`.

## The service

<!-- snippet: workshop.sw#every-request -->
```stitchwort
--| Whatever is asked of the service, every finished job still has its
--| charge, with other requests using the database too. Proof idea: the
--| law of whole services (`Http.Routes.everyRespond`) asks one proof for
--| each route; a route that only reads leaves the shop as it was, and the
--| two that write have the two theorems above.
theorem everyRequestKeepsCharged ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps Shop.Charged shop way (Sql.outcome (() => answer ())))
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _ (booking => bookedKeeps shop way booking before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, bill) => finishedKeeps shop way id bill before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (owner => before) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )
```

`Http.Routes.everyRespond` is [chapter 13](13-a-service-that-remembers.md)'s law. It wants the property with the routes' answer left open (`answer`), a proof for the library's 404 and for its 405, and one proof for each route in order. A route that only reads has `before`, or `(listedReads day).keeps before` ([below](#handlers-of-other-shapes)). Add a route that marks a job done without charging, and this theorem stops compiling. The proofs go by place. With one left out, or one too many, the error says how many there are and how many the routes take, and lists the routes.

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

## An empty shop

Both theorems begin with a shop that keeps the rule. So there must be one:

<!-- snippet: workshop.sw#empty -->
```stitchwort
--| A shop with no jobs has no finished job without a charge.
theorem emptyCharged: ({ jobs = [], charges = [] }: Shop).Charged := (j none => Void.impossible none)
```

Always prove this too. If a rule contradicts itself, no shop keeps it, and every theorem of the form "if the rule held before" can be proved and says nothing. A database that already has rows is not known to keep the rule: look, with a query such as chapter 14's `uncharged`.

That is the whole proof for the workshop. The rest of the chapter is for a rule or a handler that needs more: read a section when you need it.

## What you may take for granted

The proof knows what your rule says of the shop, and no more. If it needs another fact, put that fact in the rule, before you prove a handler.

**No two jobs have the same number.** This is the fact you will want most, and it is ready made. Make the rule a record, with a field `keyed: Jobs.table.Keyed shop` beside its own, as `Tallied` has [below](#two-reads-and-a-write-between-them). Give such a record to `Sql.keeps` as `(shop => Sound shop)`, `Sound` being its name.

Each write then proves `keyed` in one line:

| After | Write |
|---|---|
| an `add` | `Sql.Table.addKeyed done` |
| a `set` (`changes` is its list) | `Sql.Table.setKeyed [changes := [Sql.to .done True]] .id (Sql.is id) done` |

To use the fact, `Sql.Table.sameRow` says that two jobs with one number are one job. [sql-keeps-loop.sw](../../examples/accept/sql-keeps-loop.sw) has both. The same row read twice by its key is then the same row, whatever `way` each read had: `Jobs.table.firstByKey .id id way.asked way shop keyed byComputing` says so ([sql-any-order.sw](../../examples/accept/sql-any-order.sw)). For two columns that are unique together there is `sameRowAll`: `Stocks.table.sameRowAll (.item, .room) keyed inA inB sameItem sameRoom (Inl byComputing) byComputing`.

**What a foreign key says** needs no field. A table's law `deleteIntact` says that after a saved delete no row points at a removed one, and `setIntact` and `changeIntact` say it of the other writes. `Sql.Link.intactFinds` then gives the row pointed at.

**What a `check` constraint says** is a fact if the table declares it with `.withCheck` ([chapter 14](14-a-service-with-a-database.md#a-rule-about-one-row)). `Bookings.table.Checked hall` says that every booking keeps every rule of the table's. Each kind of write has a law for it, and `rowKeeps` gives what one rule says of one row ([examples/hall.sw](examples/hall.sw)):

<!-- snippet: hall.sw#check-laws -->
```stitchwort
--| A booking that was moved ends after it starts, if every booking did before.
theorem movedChecked ∀ (hall after: Hall) (id starts: Nat) (before: Bookings.table.Checked hall)
    (done: (startAt id starts).apply hall = Ok after):
    Bookings.table.Checked after :=
  Sql.Table.setChecked .id (Sql.is id) before done

--| What the rule says of one of them.
theorem inOrder ∀ (hall: Hall) (booking: Booking) (checked: Bookings.table.Checked hall)
    (there: booking ∈ hall.bookings):
    (booking.starts < booking.ends) = True :=
  Bookings.table.rowKeeps "ends_after_start" checked there
```

The others are `insertChecked`, `addChecked`, `changeChecked` and `deleteChecked`. Of a row that was just saved, `insertKeepsCheck` and `changeKeepsCheck` say it with nothing known before.

**A saved `setExisting`** is a saved `set`, so the laws of `set` serve for it: `(Jobs.table.setExistingSaved shop after [Sql.to .done True] ((Sql.is id).on .id) done).left`.

## What a read found

Often the proof must know what row the handler has: that it is in the table, and has the number asked for. Prove that in a theorem of its own, and use the theorem in the handler's proof:

<!-- snippet: workshop.sw#found -->
```stitchwort
--| The job that `jobById` finds is one of the shop's, and has that number.
theorem jobFound ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (job: Job)
    (found: (jobById id).first.means way shop = Some job):
    job ∈ shop.jobs ∧ job.id = id :=
  let (there, isIt) :=
    Jobs.table.all.whereSound ((Sql.is id).on .id) shop job (Sql.Query.firstFrom (jobById id) way shop job found)
  (there, Sql.isSound .id id job isIt)
```

For all the rows of a read, the theorem is about each of them. Only the step from the read to the query's rows is another, `allowedFrom` with `fetchAllowed`. This one is about `under`, chapter 14's query for the charges under a sum:

<!-- snippet: workshop.sw@underFound -->
```stitchwort
theorem underFound ∀ (shop: Shop) (way: Sql.Way) (pence: Nat) (charge: Charge)
    (found: charge ∈ (under pence).reading.means way shop):
    charge ∈ shop.charges ∧ charge.pence < pence :=
  let among := (under pence).allowedFrom shop _ ((under pence).fetchAllowed way shop) charge found
  let (there, isUnder) := Charges.table.all.whereSound ((Sql.lessThan pence).on .pence) shop charge among
  (there, rewrite Sql.lessThanHoldsNat .pence pence charge at isUnder then isUnder)
```

`Sql.isSound` is for `Sql.is`. Another test has a law of its own, here `Sql.lessThanHoldsNat`.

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
  match Sql.Closed.aroundIs with
    | Witness closed same =>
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
                      | Ok after =>
                        recountTallied firm noted after _ item room pieces id row before recorded found saved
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

**What the loop saved.** This theorem is the same for every such loop. Put in your own table, its number's column, and the function that makes a row:

<!-- snippet: ../../../examples/accept/sql-keeps-list.sw@linesSaved -->
```stitchwort
theorem linesSaved ∀ (middle after: Shop) (order: Nat) (asked: List Asked) (keys: List Nat)
    (allowed: Sql.Add.AllowsAll (asked.map (newLine order)) middle (Ok (keys, after))):
    Sql.Table.AddedEach Shop Line Asked Lines.table (Sql.column .id) (lineOf order) asked middle after keys :=
  Lines.table.addEachSaved
    (Sql.column .id)
    (lineOf order)
    byComputing
    (line id => byComputing)
    (shop old new => byComputing)
    (shop => byComputing)
    asked
    middle
    after
    keys
    allowed
```

`allowed` says that all the lines were saved, one after another, that they were given the numbers `keys`, and that they left the shop `after`. The answer is a record. Its field `left` says what `after` is: `middle`, with the new lines in front of the old ones. `many` says that there are as many numbers as lines, `distinct` that no two are alike, and `unused` that no line had one of them before. The four `byComputing` are facts about the table, and stay as they are.

**The write's theorem**, as for any other write, but about the order and its lines together:

<!-- snippet: ../../../examples/accept/sql-keeps-list.sw@placedLinked -->
```stitchwort
theorem placedLinked ∀ (shop middle after: Shop) (customer: Text) (order: Nat) (asked: List Asked) (keys: List Nat)
    (before: shop.Linked) (saved: (newOrder customer).Allows shop (Ok (order, middle)))
    (allowed: Sql.Add.AllowsAll (asked.map (newLine order)) middle (Ok (keys, after))):
    after.Linked :=
  rewrite (linesSaved middle after order asked keys allowed).left,
      (newOrder customer).savedIs shop order middle saved then
    Sql.Table.addedEvery
      (line => ∃ (its ∈ [{ id = order, customer }, ..shop.orders]) => its.id = line.order)
      (lineOf order)
      asked
      keys
      shop.lines
      (line member =>
        let (its, there, isIts) := before line member
        (its, Inr there, isIts))
      (one member id => (_, Inl byComputing, byComputing))
```

`middle` is the shop with the order and none of its lines. The two rewrites turn the goal into one about `shop`: first what the loop did, then what the first add did. Now every line, old or new, must belong to an order. `Sql.Table.addedEvery` asks for that in two parts:

- **The old lines.** Each had its order `before`, and that order is still there: `Inr`, behind the new one.
- **The new lines.** Each has the new order, which is the first in the list: `Inl`.

The first thing it is given is what must be true of a line, and the next four are the function, the list, the numbers and the old lines.

**The handler.** It begins like the others. After the order's add comes the law for a loop of adds, `Sql.Within.forEachAdds`:

<!-- snippet: ../../../examples/accept/sql-keeps-list.sw@placedKeeps -->
```stitchwort
theorem placedKeeps ∀ (shop: Shop) (way: Sql.Way) (customer: Text) (asked: List Asked) (before: shop.Linked):
    Sql.keepsAnswering Shop.Linked (Placed asked) shop way (Sql.outcome (() => placed customer asked)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match ran: (newOrder customer).onModel way shop with
          | Err _ => (before, Trivial)
          | Ok (order, middle) =>
            let saved := Sql.Add.onModelSaved (newOrder customer) way shop middle order ran
            Sql.Within.forEachAdds
              (newLine order) _
              (one now way rest goesOn =>
                match added: (newLine order one).onModel way now with
                  | Err _ => (before, Trivial)
                  | Ok (id, next) => goesOn id next (Sql.Add.onModelSaved _ way now next id added))
              asked
              middle
              way.next
              (_ => order)
              (keys after later allowed =>
                (
                  placedLinked shop middle after customer order asked keys before saved allowed,
                  placedLines shop middle after customer order asked keys before saved allowed
                ))
```

Each arm is a pair, because this theorem promises something [about the answer](#about-the-answer) too: that the order has the lines asked for and no other. For the rule alone, leave out the right half of each pair. What `forEachAdds` is given, in order:

1. **The add of one turn**, `newLine order`, and `_` for the turn as the handler writes it.
2. **One turn.** `now` is the shop as the turns before left it. If the line is refused, the whole transaction is undone, so the proof is the one for the shop at the start. If it is saved, `goesOn` is the rest, and wants to know that it was.
3. **The list, the shop and the `way`** that the loop begins with. One add came before it, so that is `way.next`.
4. **What the handler does after the loop.** Here it answers `order`.
5. **The end**, where all the lines were saved: the write's theorem.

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
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match none: (waitingFor booking.bike).any.value shop with
          | True => before
          | False =>
            match ran: (book booking.bike booking.owner).onModel way shop with
              | Ok (id, after) =>
                bookOnce shop after booking.bike booking.owner id before none
                  (Sql.Add.onModelSaved _ way shop after id ran)
              | Err clash => before
```

`Sql.isFinds` is the proof for a `.whereIs`, and `Sql.isNullFinds` for a `Sql.isNull`. For a comparison, rewrite with its law, such as `Sql.atMostHoldsNat` or `Sql.atMostHoldsDate`: [sql-none-found.sw](../../examples/accept/sql-none-found.sw) does it for days that may not overlap. With one proof missing the error lists the tests. A handler that fetched the rows, or the first of them, has `fetchNone` and `firstNone`, and gives what they say to `noneFound`.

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

Write the function so that it gives 0 for the rows of another coach, rather than filtering them out first. `sumWhereIs` then says that the database's sum and the list's are one number. For a count there is `countWhereIs`, where a row counts 1 or 0, and for another condition than `.whereIs` there are `sumWhere` and `countWhere`.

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

`addSum` says that an add puts the new row's part on the sum, and `deleteSumLe` that a delete makes no sum larger, whichever rows go. To know the sum exactly there are `deleteSum`, for a row deleted by its key, `setSum` and `changeSum`, for one changed by its key, and `deleteThatSum`. `setSumSame` is for a `set` of something that isn't counted. Each takes `done`, that the write was saved. The rest of the file is the handler and its proof, where `takenIs` turns the handler's own test into `free`.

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

There is no time in this rule, and that is why it can be proved. A rule such as "sold, or still running now" would need a `now`, and every request has its own.

The handlers follow, as before. This is the booking's:

<!-- snippet: theatre.sw@bookedKeeps -->
```stitchwort
theorem bookedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (fits: theatre.Fits):
    Sql.keeps Theatre.Fits theatre way (Sql.outcomeAt now booked) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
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

The function is about one turn: each read is given a shop that keeps the rule and goes on, and `byComputing` is the end. `flatMapThen` takes a second function, for what the handler does after the loop; `map` and `forEach` have the same two. A loop that writes is proved like this too, if each write keeps the rule in any shop that does. For a handler that reads the clock, write `Sql.StepsWithClock`.

**With no transaction** round a read and a write there is a *gap* between them. Others may change the shop there, so the proof has to go on from any shop that keeps the rule, and not from the one that was read.

Where the write rests on what was read, that often can't be done, and that is how the mistake is found: [sql-keeps-race.sw](../../examples/accept/sql-keeps-race.sw) has a handler that keeps its rule only with its transaction. Where it can, the proof gives a pair at the gap: that the rule holds there, and what happens from any later shop. [sql-keeps.sw](../../examples/accept/sql-keeps.sw) has such a proof, with a call to another service in the gap.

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

The rule is that every finished job says who did it. First comes a theorem about the write, as always. In the handler's proof, open the transaction, and then name with `let` each thing the handler decides: what its reads found and what its write gave.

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
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        let known := (Jobs.table.all |> .whereIs .id job).any.value shop
        let there := (Mechanics.table.all |> .whereIs .id mechanic).any.value shop
        let saving := (signed job mechanic).apply shop
        cases known, there, saving then byFacts [signedKeeps]
```

`cases known, there, saving` makes one case for each way the handler can end. In each, what the case says is a fact that `byFacts` can use, so `signedKeeps` applies where the write was saved.

Name every deciding value: `cases` then splits nothing else, and that keeps it quick. To see a case that stays open, write `?` in place of `byFacts`.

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
  match Sql.Closed.aroundIs with
    | Witness closed same =>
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
Http.Route.onKeeps _ _ _ _ _ ((id, bill) => (finishedAnswers shop way id bill before).keeps) (error refused => before)
```

`Sql.everyMixtureAnswers` is the law for all requests at once.

## What is trusted

`stitchwort audit` lists what a theorem rests on ([chapter 10](10-proofs.md)):

<!-- output: audit workshop.sw --no-search everyRequestKeepsCharged everyMixtureKeepsCharged -->
```
✓ everyRequestKeepsCharged
    rests on the meaning `latest` (workshop.sw:210) gives to the text `latestText`, which nothing checks against the text
✓ everyMixtureKeepsCharged
    rests on the meaning `latest` (workshop.sw:210) gives to the text `latestText`, which nothing checks against the text
audited 2 theorems: 0 failed, 0 with warnings, 2 passed
```

The meaning given to an SQL text is named under each theorem that mentions it: if `latest`'s function and its text disagree, the theorem is about the function. Here that route only reads, so the rule would survive it. An order, condition, read or write that you build by hand from the library's records, instead of with its functions, is named the same way; a table's own definition isn't, and is taken at its word: its name and columns are compared with the database when the service starts, but not what the program calls them. With no names, `audit workshop.sw` goes over every theorem, and adds what `main` can do and which library functions the runtime runs as its own code ([chapter 12](12-write-a-service.md)).

Three more things stand between the theorems and the real service:

- **PostgreSQL does what the model says.** That is tested, by running generated statements on both and comparing, and not proved. That transactions behave as if they ran one at a time is PostgreSQL's own promise ([Transaction Isolation](https://www.postgresql.org/docs/current/transaction-iso.html)). That each request's own fall in the order it did them is our reasoning, for a single server and not for reads sent to a replica.
- **Nobody else writes the tables.** Another program, a migration or an `update` typed by hand has to keep the rule as well. A row put in with a number written by hand can also make a later booking `Taken`, which never happens on the model.
- **The library's own functions are used.** In a `Sql.Write` or a `Sql.Reading` put together by hand as a record, or a handler of your own for `Sql`, nothing checks that the SQL does what the model does.

Rows in no order are not among them. PostgreSQL may give the same rows in two orders, even twice in one transaction, and a theorem about every `way` is about all of those. A handler that leans on an order can't be proved, and needs an `orderBy` that ends with the key.

**After a `Fail`.** On the model the database never fails, so these theorems say nothing of a handler that catches a `Fail` outside a transaction and then uses the database again. If you must write one, state its theorem with `Sql.keepsThroughFailures` ([sql-keeps-failures.sw](../../examples/accept/sql-keeps-failures.sw)).

**SQL text.** A handler that fetches a text with no `meaning` can't be proved to keep a rule. What is left to prove is then `Sql.NeedsMeaning "select …"`, which has no proof.
