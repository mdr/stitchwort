--| Laws for a proof about a handler inside a transaction, one for each kind of
--| step it takes. Each leaves the rest of the handler as it is written, so a
--| `match` on what comes next finds it, however large the tables are.
--| Nothing here is about invoices.
namespace Billing.Steps

import Std (Bool, Effect, Fail, Http, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Fit (Fits)

--| What is left of a transaction keeps the rule.
def Rest [r: Type] (rule: db → Prop) (closed: Sql.Closed) (start now: db)
    (way: Sql.Way) (rest: () → {Sql db, Fail, Throw r} a):
    Prop :=
  Sql.Within rule (left _ => rule left) closed start now way rest

--| It looks for a row.
theorem finding ∀ [db row a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (query: Sql.Query db row) (rest: Option row → {Sql db, Fail, Throw r} a)
    (each: ∀ (found: Option row) => query.first.means way now = found
      → Rest rule closed start now way.asked (() => rest found)):
    Rest rule closed start now way (() => rest query.first.fetch) :=
  each (query.first.means way now) byComputing

--| It asks for a total.
theorem totalling ∀ [db t a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (one: Sql.One db t) (rest: t → {Sql db, Fail, Throw r} a)
    (each: ∀ (found: t) => one.value now = found → Rest rule closed start now way.asked (() => rest found)):
    Rest rule closed start now way (() => rest one.fetch) :=
  each (one.value now) byComputing

--| It saves a write.
theorem saving ∀ [db a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (write: Sql.Write db) (rest: Result () Sql.Clash → {Sql db, Fail, Throw r} a)
    (refused: ∀ (clash: Sql.Clash) => Rest rule closed start now way (() => rest (Err clash)))
    (saved: ∀ (after: db) => write.apply now = Ok after → Rest rule closed start after way (() => rest (Ok ()))):
    Rest rule closed start now way (() => rest write.save) :=
  match ran: write.apply now with
    | Err clash => refused clash
    | Ok after => saved after ran

--| It adds a row the database numbers.
theorem adding ∀ [db a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (add: Sql.Add db) (rest: Result Nat Sql.Clash → {Sql db, Fail, Throw r} a)
    (refused: ∀ (clash: Sql.Clash) => Rest rule closed start now way.next (() => rest (Err clash)))
    (saved: ∀ (made: Nat) (after: db) => add.Allows now (Ok (made, after))
      → Rest rule closed start after way.next (() => rest (Ok made))):
    Rest rule closed start now way (() => rest add.save) :=
  match ran: add.onModel way now with
    | Err clash => refused clash
    | Ok (made, after) => saved made after (Sql.Add.onModelSaved add way now after made ran)

--| It goes one way or the other on a test.
theorem testing ∀ [db a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (asks: Bool) (ifSo ifNot: () → {Sql db, Fail, Throw r} a)
    (so: asks = True → Rest rule closed start now way ifSo)
    (no: asks = False → Rest rule closed start now way ifNot):
    Rest rule closed start now way (() => if asks then ifSo () else ifNot ()) :=
  match asks with
    | True => so byComputing
    | False => no byComputing

--| It refuses the request, so all it did is taken back.
theorem refusing ∀ [db a: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    [status: Http.Status] [code message: Text] (kept: rule start):
    Rest [a := a] [r := Http.ApiError] rule closed start now way (() => Http.refuse status code message) :=
  kept

--| It fetches the rows of an ordered query, whatever they are.
theorem listing ∀ [db row out a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (query: Sql.Ordered db row out) (rest: List out → {Sql db, Fail, Throw r} a)
    (each: ∀ (found: List out) => Rest rule closed start now way.asked (() => rest found)):
    Rest rule closed start now way (() => rest query.fetch) :=
  each _

--| A program that is one transaction keeps the rule if what it does inside does.
theorem transactionKeeps ∀ [db a r: Type] (rule: db → Prop) (start: db) (way: Sql.Way)
    (body: () → {Sql db, Fail, Throw r} a) (before: rule start)
    (inner: ∀ (closed: Sql.Closed) => Rest rule closed start start way body):
    Sql.keeps rule start way (Sql.outcome (() => Sql.transaction body)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then inner closed

--| `Http.Route.onKeeps`, where the proof about the handler may also use that
--| the path read its value from the request.
theorem onKeepsRead ∀ [a: Type] [e: Effect.Effects] (method: Http.Method) (path: Path a)
    (handler: a → {Fail, Throw ApiError | e} Response) (request: Request)
    (holds: (() → {Fail, Throw ApiError | e} Response) → Prop)
    (answers: ∀ (value: a) => path.read request request.path = Fits (value, []) → holds (() => handler value))
    (refuses: ∀ (error: ApiError) => holds (() => Throw.throw error)):
    Route.Keeps e (Route.on method path handler) request holds :=
  Http.Route.Keeps.Kept
    (taken run ran =>
      match reads: path.read request request.path with
        | Fits (value, []) =>
          let same: (() => handler value) = run := cases
          rewrite <- same then answers value byComputing)
    (taken error ran => refuses error)
