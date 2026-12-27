namespace Shop.Handlers

-- Each handler that writes, gone through once, for any rule: what is left to say is what its writes do.
import Std (Bool, Clock, Date, Fail, Http, Instant, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Request)
import Std.Json.Replace (Value)
import Std.Sql.Clash (CheckFails, Missing)
import Shop.Api (Api, Change, NewHire, Standing)
import Shop.Store (Clerk, Hired, Hires, Shop)
import Shop.Store (..)
import Shop.Service (..)

--| A hire saved in this shop, when nothing was in its way, keeps the rule.
def HireKeeps (rule: Shop → Prop) (shop: Shop): Prop :=
  ∀ (after: Shop) (bike: Nat) (customer phone: Text) (starts ends: Date) (id: Nat) =>
    (inTheWay bike starts ends).any.value shop = False
      → (hire bike customer phone starts ends).Allows shop (Ok (id, after))
      → rule after

--| And so do new days for a hire, when no other was in their way.
def MoveKeeps (rule: Shop → Prop) (shop: Shop): Prop :=
  ∀ (after: Shop) (id: Nat) (hired: Hired) (starts ends: Date) => hired ∈ shop.hires
    → hired.id = id
    → (inTheWayOf id hired.bike starts ends).any.value shop = False
    → (move id starts ends).apply shop = Ok after
    → rule after

theorem hiredIfFreeKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (new: NewHire) (before: rule shop)
    (hires: HireKeeps rule shop):
    Sql.keepsGiving rule (_ => Unit) shop way (Sql.outcome (() => hiredIfFree new)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match none: (inTheWay new.bike new.from new.to).any.value shop with
      | True => (before, ())
      | False =>
        match ran: (hire new.bike new.customer new.phone new.from new.to).onModel way.asked shop with
          | Err (CheckFails _ _) => before
          | Err (Missing _ _ _) => before
          | Err _ => before
          | Ok (id, after) => (
            hires after new.bike new.customer new.phone new.from new.to id none
              (Sql.Add.onModelSaved _ way.asked shop after id ran),
            ()
          )

theorem hiredAtKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (now: Instant) (new: NewHire) (before: rule shop)
    (hires: HireKeeps rule shop):
    Sql.keepsGiving rule (_ => Unit) shop way (Sql.outcome (() => hiredAt new now)) :=
  match new.from < now.date with
    | True => before
    | False =>
      match isPhone new.phone with
        | False => before
        | True => hiredIfFreeKeeps shop way new before hires

--| The same of the route, which asks the time first and writes the answer last.
theorem hiredKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (now: Instant) (answers: Client.Answers)
    (new: NewHire) (before: rule shop)
    (hires: HireKeeps rule shop):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => Api.hire.write (hiredAt new (Clock.now ())))) :=
  Sql.keepsThenCallingAt
    [first := hiredAt new]
    [next := _ => Api.hire.write]
    (hiredAtKeeps shop way now new before hires)
    (_ _ _ _ => byComputing)

--| What `forStaff` runs keeps a rule if it does so in the transaction, for somebody who works here.
theorem forStaffKeeps ∀ [rule: Shop → Prop] [a: Type] (shop: Shop) (way: Sql.Way) (request: Request)
    (handler: Clerk → {Sql Shop, Fail, Throw ApiError} a) (before: rule shop)
    (inside: ∀ (closed: Sql.Closed) (clerk: Clerk) => Sql.Within rule
      (left _ => rule left)
      closed
      shop
      shop
      way.asked
      (() => handler clerk)):
    Sql.keeps rule shop way (Sql.outcome (() => forStaff request handler)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (clerkBy token).first.means way shop with
          | None => before
          | Some clerk => inside closed clerk

theorem changedKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (request: Request) (id: Nat) (change: Change)
    (before: rule shop) (backs: (giveBack id).Keeps rule)
    (moves: MoveKeeps rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => forStaff request (changed id change))) :=
  forStaffKeeps shop way request (changed id change) before (closed clerk =>
    match found: (hireById id).first.means way.asked shop with
      | None => before
      | Some hired =>
        let (there, its) := Hires.table.all.firstWhereIs .id id way.asked shop hired found
        match change.returned == Value True with
          | True =>
            match saved: (giveBack id).apply shop with
              | Ok after => backs shop after before saved
              | Err (CheckFails _ _) => before
              | Err (Missing _ _ _) => before
              | Err _ => before
          | False =>
            match hired.standing == Returned with
              | True => before
              | False =>
                let starts := change.from.on hired.starts
                let ends := change.to.on hired.ends
                match none: (inTheWayOf id hired.bike starts ends).any.value shop with
                  | True => before
                  | False =>
                    match saved: (move id starts ends).apply shop with
                      | Ok after => moves after id hired starts ends there its none saved
                      | Err (CheckFails _ _) => before
                      | Err (Missing _ _ _) => before
                      | Err _ => before)
