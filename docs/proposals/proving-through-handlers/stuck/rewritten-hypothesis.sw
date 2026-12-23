-- Not accepted: a hypothesis rewritten with `rewrite … at refused then`
-- can't be a scrutinee beside the term it now mentions (E-MATCH-MOTIVE,
-- "one scrutinee of this `match` is part of another"). The same proof by
-- `match reify` is `refusedBookingStoresNothing` in ../handlers-proofs.sw.
-- Appended after it.

theorem refusedBookingByLaws ∀ (world: World) (request: Request)
    (refused: (answer world request).snd.status ≠ 201):
    (answer world request).fst.parcels = world.parcels :=
  match request.method, request.path, refused with
    | Post, ["parcels"], refused =>
      rewrite Throw.isItsResult (() => authenticate tokens request),
          Fail.isItsResult (() => Booking.fromJson request.body) at refused then
        rewrite Throw.isItsResult (() => authenticate tokens request),
            Fail.isItsResult (() => Booking.fromJson request.body) then
          match Throw.toResult (() => authenticate tokens request), refused with
            | Err error, _ => byComputing
            | Ok user, refused => ?
    | Get, ["parcels", id], _ => rewrite Throw.isItsResult (() => authenticate tokens request) then cases
    | _, _, _ => byComputing
