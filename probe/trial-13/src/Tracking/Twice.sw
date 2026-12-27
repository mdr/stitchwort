namespace Tracking.Twice

import Std (Clock, Empty, Eq, Fail, Instant, List, Nat, Option, Ord, Result, Sql, Text, Throw, byDecision)
import Tracking.Store (Kept, Parcel, Parcels, Shop, keep, keepNewer, parcelById)
import Tracking.Store.Shop (noteOf)

--| The shop that keeping a parcel leaves.
def kept (now: Instant) (way: Sql.Way) (shop: Shop) (parcel: Parcel): Shop :=
  (Sql.onModel shop way (Sql.outcomeAt [r := Empty] now (() => keepNewer parcel))).fst

--| The same, said without the program.
def put (way: Sql.Way) (shop: Shop) (parcel: Parcel): Shop :=
  let saved := match (Parcels.table.insertOrChange parcel).apply shop with
    | Ok after => after
    | Err _ => shop
  match (parcelById parcel.id).first.means way shop with
    | None => saved
    | Some row => if row.updated ≥ parcel.updated then shop else saved

theorem keptIsPut ∀ (now: Instant) (way: Sql.Way) (shop: Shop) (parcel: Parcel):
    kept now way shop parcel = put way shop parcel :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (parcelById parcel.id).first.means way shop with
      | None =>
        match (Parcels.table.insertOrChange parcel).apply shop with
          | Ok _ => byComputing
          | Err _ => byComputing
      | Some row =>
        match row.updated ≥ parcel.updated with
          | True => byComputing
          | False =>
            match (Parcels.table.insertOrChange parcel).apply shop with
              | Ok _ => byComputing
              | Err _ => byComputing

--| What the database promises of the parcels: no two have one key, and every note's parcel is there.
type Sound (shop: Shop): Prop = {
  keyed: Parcels.table.Keyed shop,
  noted: noteOf.back.intact shop
}

--| The shop has this parcel, in this state or a later one.
def Settled (parcel: Parcel) (shop: Shop): Prop := ∃ (r ∈ shop.parcels) => r.id = parcel.id ∧ parcel.updated ≤ r.updated

theorem putSound ∀ (way: Sql.Way) (shop: Shop) (parcel: Parcel) (sound: Sound shop): Sound (put way shop parcel) :=
  let saving: Sound
    (match (Parcels.table.insertOrChange parcel).apply shop with
      | Ok after => after
      | Err _ => shop) :=
    match saved: (Parcels.table.insertOrChange parcel).apply shop with
      | Err _ => sound
      | Ok after => {
        keyed = Sql.Table.insertOrChangeKeyed saved,
        noted = Parcels.table.insertOrChangeIntact shop after parcel saved noteOf.back (Inl byComputing)
      }
  match (parcelById parcel.id).first.means way shop with
    | None => saving
    | Some row =>
      match row.updated ≥ parcel.updated with
        | True => sound
        | False => saving

--| The one row that a read by id finds is the row that has the id.
theorem found ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop)
    (id: Nat) (r: Parcel)
    (there: r ∈ shop.parcels)
    (its: r.id = id):
    (parcelById id).first.means way shop = Some r :=
  match read: (parcelById id).first.means way shop with
    | None =>
      let none := Sql.Query.firstNone (parcelById id) way shop read
      let one := Sql.Table.onlyRow (table := Parcels.table) (of := .id) sound.keyed there its byComputing
      let clash: [r] = [] := Eq.trans one.flipped none
      cases
    | Some row =>
      let (member, same) := Sql.Query.firstWhereIs Parcels.table.all .id id way shop row read
      Eq.cong Some
        (Sql.Table.sameRow
          (table := Parcels.table)
          (of := .id)
          sound.keyed
          member
          there
          (Eq.trans same its.flipped)
          byComputing
          byComputing)

theorem settledStays ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop) (parcel: Parcel)
    (settled: Settled parcel shop):
    put way shop parcel = shop :=
  match settled with
    | (r, there, its, newer) => put.eq.some.ifTrue way shop parcel r (found way shop sound parcel.id r there its) newer

theorem notAfterItself ∀ (time: Instant): time ≤ time := rewrite Ord.compareSelf time then byDecision

theorem saves ∀ (shop: Shop)
    (sound: Sound shop) (parcel: Parcel)
    (holds: (Parcels.table.insertOrChange parcel).refused = None):
    ∃ (after: Shop) => (Parcels.table.insertOrChange parcel).apply shop = Ok after :=
  (
    _,
    Sql.Table.insertOrChangeSucceeds Parcels.table shop parcel sound.keyed holds
      (_ => .impossible)
      (_ => .impossible)
      (referrer member =>
        match member with
          | Inl same =>
            rewrite same.flipped then
              Sql.Table.insertOrChangeStillThere Parcels.table noteOf parcel sound.noted byComputing
                (_ => byComputing)
                (_ => byComputing)
          | Inr none => none.impossible)
  )

theorem settles ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop) (parcel: Parcel)
    (holds: (Parcels.table.insertOrChange parcel).refused = None):
    Settled parcel (put way shop parcel) :=
  let (after, saved) := saves shop sound parcel holds
  let new := (Parcels.table.insertOrChangeRow shop after parcel saved parcel).backward (Inl byComputing)
  match read: (parcelById parcel.id).first.means way shop with
    | None => rewrite saved then (parcel, new, byComputing, notAfterItself parcel.updated)
    | Some row =>
      match newer: row.updated ≥ parcel.updated with
        | True =>
          let (member, same) := Sql.Query.firstWhereIs Parcels.table.all .id parcel.id way shop row read
          (row, member, same, newer.read)
        | False => rewrite saved then (parcel, new, byComputing, notAfterItself parcel.updated)

--| One page's rows, kept one after another.
def putAll (way: Sql.Way) (shop: Shop) (page: List Parcel): Shop := page.foldLeft shop (put way)

theorem putAllSound ∀ (way: Sql.Way) (shop: Shop) (page: List Parcel)
    (sound: Sound shop):
    Sound (putAll way shop page) :=
  match page with
    | [] => sound
    | [first, ..rest] => putAllSound way (put way shop first) rest (putSound way shop first sound)

--| Keeping another parcel puts no older state over this one.
theorem settledLasts ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop) (parcel other: Parcel)
    (settled: Settled parcel shop):
    Settled parcel (put way shop other) :=
  let (r, there, its, newer) := settled
  match same: r.id = other.id with
    | True =>
      match later: r.updated ≥ other.updated with
        | True =>
          rewrite put.eq.some.ifTrue way shop other r (found way shop sound other.id r there same.read) later then
            settled
        | False =>
          rewrite put.eq.some.ifFalse way shop other r (found way shop sound other.id r there same.read) later then
            match saved: (Parcels.table.insertOrChange other).apply shop with
              | Err _ => settled
              | Ok after =>
                let new := (Parcels.table.insertOrChangeRow shop after other saved other).backward (Inl byComputing)
                (other, new, Eq.trans same.read.flipped its, arithmetic)
    | False =>
      let saving: Settled parcel
        (match (Parcels.table.insertOrChange other).apply shop with
          | Ok after => after
          | Err _ => shop) :=
        match saved: (Parcels.table.insertOrChange other).apply shop with
          | Err _ => settled
          | Ok after => (
            r,
            (Parcels.table.insertOrChangeRow shop after other saved r).backward (Inr (there, rewrite same)),
            its,
            newer
          )
      match (parcelById other.id).first.means way shop with
        | None => saving
        | Some row =>
          match row.updated ≥ other.updated with
            | True => settled
            | False => saving

--| The database can't hold this parcel, or the shop has it in this state or a later one.
def Dealt (parcel: Parcel) (shop: Shop): Prop :=
  (Parcels.table.insertOrChange parcel).refused ≠ None ∨ Settled parcel shop

theorem dealtStays ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop) (parcel: Parcel)
    (dealt: Dealt parcel shop):
    put way shop parcel = shop :=
  match dealt with
    | Inr settled => settledStays way shop sound parcel settled
    | Inl cant =>
      match why: (Parcels.table.insertOrChange parcel).refused with
        | None => (cant why).impossible
        | Some _ =>
          match (parcelById parcel.id).first.means way shop with
            | None => rewrite why
            | Some row =>
              match row.updated ≥ parcel.updated with
                | True => byComputing
                | False => rewrite why

theorem dealtLasts ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop)
    (parcel: Parcel) (page: List Parcel)
    (dealt: Dealt parcel shop):
    Dealt parcel (putAll way shop page) :=
  match page with
    | [] => dealt
    | [first, ..rest] =>
      dealtLasts way
        (put way shop first)
        (putSound way shop first sound)
        parcel
        rest
        (match dealt with
          | Inl cant => Inl cant
          | Inr settled => Inr (settledLasts way shop sound parcel first settled))

theorem pageDeals ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop)
    (page: List Parcel) (parcel: Parcel)
    (here: parcel ∈ page):
    Dealt parcel (putAll way shop page) :=
  match page with
    | [first, ..rest] =>
      let after := putSound way shop first sound
      match here with
        | Inl isFirst =>
          dealtLasts way
            (put way shop first)
            after
            parcel
            rest
            (rewrite isFirst then
              match holds: (Parcels.table.insertOrChange parcel).refused with
                | None => Inr (settles way shop sound parcel holds)
                | Some _ => Inl (none => cases))
        | Inr later => pageDeals way (put way shop first) after rest parcel later

theorem allDealtStays ∀ (way: Sql.Way) (shop: Shop)
    (sound: Sound shop) (page: List Parcel)
    (dealt: ∀ (parcel: Parcel) => parcel ∈ page → Dealt parcel shop):
    putAll way shop page = shop :=
  match page with
    | [] => byComputing
    | [first, ..rest] =>
      rewrite dealtStays way shop sound first (dealt first (Inl byComputing)) then
        allDealtStays way shop sound rest (parcel here => dealt parcel (Inr here))

theorem foldKept ∀ (now: Instant) (way: Sql.Way) (page: List Parcel) (shop: Shop):
    page.foldLeft shop (kept now way) = putAll way shop page :=
  match page with
    | [] => byComputing
    | [first, ..rest] => rewrite keptIsPut now way shop first then foldKept now way rest (put way shop first)

--| **The same page twice changes nothing**: after a page's parcels are kept, keeping them all again, at another time
--| and with the database answering in another order, leaves the shop exactly as it was.
theorem twiceIsOnce ∀ (shop: Shop)
    (sound: Sound shop)
    (page: List Parcel) (first second: Instant) (way other: Sql.Way):
    let once := page.foldLeft shop (kept first way)
    page.foldLeft once (kept second other) = once :=
  rewrite foldKept first way page shop, foldKept second other page (putAll way shop page) then
    let after := putAllSound way shop page sound
    allDealtStays other (putAll way shop page) after page (pageDeals way shop sound page)

--| An empty shop is sound, so the theorem isn't about nothing.
theorem emptySound: Sound ({ parcels = [], notes = [], syncs = [] }: Shop) :=
  { keyed = byDecision, noted = byComputing }
