-- What the parcel service's owner wants to be true. `check.sh` checks this
-- fragment at the end of ../microservices/layered.sw, which is not changed:
-- the theorems are about the controller, the service and the handlers as
-- they are written there, run against the in-memory parcel table.

--| The service's answer to "show me this parcel", with its typed error.
def shownTo (world: World) (user: UserId) (id: ParcelId): Result Parcel ParcelError :=
  State.run world (() =>
    parcelsInMemory (() =>
      handle ParcelService.show user id with
        | return parcel => Ok parcel
        | Throw.raise error, _ => Err error))
    |> .snd

--| Nobody is shown a parcel that isn't theirs: whatever is in the table,
--| whoever asks, and for whichever id.
theorem showsOnlyYourOwn ∀ (world: World) (user: UserId) (id: ParcelId) (parcel: Parcel)
    (shown: shownTo world user id = Ok parcel):
    parcel.owner = user :=
  match world.parcels.get id.value, shown with
    | None, shown => cases
    | Some found, shown =>
      match same: found.owner == user, shown with
        | True, shown => byFacts
        | False, shown => cases

--| What one request is answered with, and the world afterwards (the parcel
--| table and the log).
def answer (world: World) (request: Request): (World, Response) :=
  State.run world (() => inMemory (() => serve tokens request))

--| A request with no `authorization` header gets 401 (or 404 where there is
--| no such route), and nothing is stored or logged: on every route there is,
--| with any body.
theorem strangersChangeNothing ∀ (world: World) (request: Request)
    (stranger: request.headers.lookup "authorization" = None):
    answer world request = (world, unauthorized.toResponse) ∨ answer world request = (world, notFound.toResponse) :=
  match request.method, request.path with
    | Post, ["parcels"] => Inl (rewrite stranger)
    | Get, ["parcels", id] => Inl (rewrite stranger)
    | _, _ => Inr byComputing
