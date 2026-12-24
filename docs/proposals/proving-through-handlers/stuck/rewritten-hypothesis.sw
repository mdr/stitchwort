-- Accepted since SW-7730, but for the `?`: a hypothesis rewritten with
-- `rewrite … at refused then` is carried along by the `match` on the term
-- it now mentions (it was E-MATCH-MOTIVE). The `?` is left to prove. The
-- whole proof, by `match reify`, is `refusedBookingStoresNothing` in
-- ../handlers-proofs.sw.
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
