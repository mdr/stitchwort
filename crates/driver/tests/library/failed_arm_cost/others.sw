-- A rule kept by a handler, with one mistake, in an arm for every error but one,
-- which is checked in seven cases. See failed_arm_cost.rs.
import Std (Bool, Fail, List, Nat, Option, Sql, Text, Throw)
import Std.Sql.Clash (NoSuchRow)

@[sql]
type Hold = { id: Nat, show: Nat }

type Theatre = { holds: List Hold }

def Holds.table: Sql.Table Theatre Hold := Sql.table .holds (key := .id)

def holdById (id: Nat): Sql.Query Theatre Hold := Holds.table.all |> .whereIs .id id

def drop (id: Nat): Sql.Write Theatre := Holds.table.delete .id (Sql.is id)

def dropped (id: Nat): {Sql Theatre, Fail, Throw Text} () := Sql.transaction (() =>
  match (holdById id).first.fetch with
    | None => Throw.throw "no such hold"
    | Some hold =>
      match (drop id).save with
        | Ok _ => ()
        | Err _ => Throw.throw "not dropped")

def Theatre.Fine (theatre: Theatre): Prop := ∀ (hold ∈ theatre.holds) => hold.id > 0

theorem dropFine ∀ (theatre after: Theatre) (hold: Hold) (id: Nat) (before: theatre.Fine)
    (there: hold ∈ theatre.holds)
    (its: hold.id = id)
    (done: (drop id).apply theatre = Ok after):
    after.Fine :=
  rewrite (drop id).savedIs theatre after done then (hold member => before hold (List.memFilterElim _ _ member).left)

theorem droppedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (id: Nat) (before: theatre.Fine)
    (some: 0 < id):
    Sql.keeps Theatre.Fine theatre way (Sql.outcome (() => dropped id)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match found: (holdById id).first.means way theatre with
          | None => before
          | Some hold =>
            match ran: (drop id).apply theatre with
              | Err (NoSuchRow _) => before
              | Err _ => some
              | Ok after =>
                let (there, isIt) :=
                  Holds.table.all.whereSound
                    ((Sql.is id).on .id)
                    theatre
                    hold
                    (Sql.Query.firstFrom (holdById id) way theatre hold found)
                dropFine theatre after hold id before there (Sql.isSound .id id hold isIt) ran
