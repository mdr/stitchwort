-- Theorems about the parcel service that go through a helper's outcome.
-- `check.sh` checks this fragment after ../microservices/layered.sw and
-- ../proving-a-service/parcels-proofs.sw (for `answer`), neither changed.

-- 1. With `match reify`: split on what the helper did, where it is called

--| Who a request is from, or the error `authenticate` turns it away with.
def whoIs (request: Request): Result UserId ApiError :=
  handle authenticate tokens request with
    | return user => Ok user
    | Throw.raise error, _ => Err error

--| Any request `authenticate` turns away is answered with `authenticate`'s
--| own error (or 404 where there is no such route), and nothing is stored
--| or logged.
theorem turnedAwayChangesNothing ∀ (world: World) (request: Request) (error: ApiError)
    (turnedAway: whoIs request = Err error):
    answer world request = (world, error.toResponse) ∨ answer world request = (world, notFound.toResponse) :=
  match request.method, request.path with
    | Post, ["parcels"] =>
      Inl
        (match reify (() => authenticate tokens request) with
          | return user => cases
          | Throw.raise raised, _ => cases)
    | Get, ["parcels", id] =>
      Inl
        (match reify (() => authenticate tokens request) with
          | return user => cases
          | Throw.raise raised, _ => cases)
    | _, _ => Inr byComputing

--| A booking that isn't answered 201 stores no parcel: turned away, a body
--| that isn't a booking, a weight refused, the courier refusing.
theorem refusedBookingStoresNothing ∀ (world: World) (request: Request)
    (refused: (answer world request).snd.status ≠ 201):
    (answer world request).fst.parcels = world.parcels :=
  match request.method, request.path, refused with
    | Post, ["parcels"], refused =>
      match reify (() => authenticate tokens request) with
        | return user =>
          match reify (() => Booking.fromJson request.body) with
            | return booking =>
              match reify (() => Weight.parse booking.grams) with
                | return weight => cases
                | Fail.stop why, _ => byComputing
            | Fail.stop why, _ => byComputing
        | Throw.raise error, _ => byComputing
    | Get, ["parcels", id], _ =>
      match reify (() => authenticate tokens request) with
        | return user => cases
        | Throw.raise error, _ => byComputing
    | _, _, _ => byComputing

-- 2. With a law: a computation that can only throw is its result
-- The library has this law for its own `Throw` and for `Fail`
-- (`Throw.isItsResult`, `Fail.isItsResult`, SW-7728). `layered.sw` declares a
-- `Throw` of its own, as a sketch of what a framework gives, so the law is
-- proved here for that one; a service on the library's `Throw` needs none of
-- the three declarations below.

--| What a computation that can only throw did: its result, or what it threw.
def Throw.toResult (prog: () → {Throw e} a): Result a e :=
  handle prog() with
    | return result => Ok result
    | Throw.raise error, _ => Err error

--| A result as a computation: its value, or its error thrown.
def Throw.ofResult: Result a e → {Throw e} a
  | Ok value => value
  | Err error => throw error

--| A computation that can only throw is its result, thrown again. The row
--| is the whole premise: nothing is asked of `prog` but its type.
theorem Throw.isItsResult ∀ (prog: () → {Throw e} a): prog () = Throw.ofResult (Throw.toResult prog) :=
  match reify prog with
    | return result => byComputing
    | Throw.raise error, rest =>
      Std.Eq.cong (Std.Effect.Comp.Call _) (Std.Quot.funext _ _ _ _ (y => Empty.impossible y))

--| A request with the GET method changes nothing, whoever sends it.
theorem readsChangeNothing ∀ (world: World) (request: Request)
    (reading: request.method = Get):
    (answer world request).fst = world :=
  match request.method, request.path, reading with
    | Get, ["parcels", id], _ => rewrite Throw.isItsResult (() => authenticate tokens request) then cases
    | Get, _, _ => byComputing

-- 3. A helper that is answered and goes on: one law for its handler

--| A program that only uses the parcel table, run on a table: the table
--| afterwards, and the result.
def inTable (world: World) (prog: () → {Parcels} a): (World, a) := State.run world (() => parcelsInMemory prog)

--| Sequencing under the table's handler: running `t` and then `k` is
--| running `t`, then `k` on the table `t` left. By induction on what `t`
--| does (its tree), one case for each operation of `Parcels`.
theorem inTableThenTree ∀ (t: () → {Parcels} a)
    (tree: Std.Effect.AlwaysTree (x => Unit) (t ()))
    (k: a → {Parcels} b) (world: World):
    inTable world (() => k (t ())) = (let (mid, x) := inTable world t; inTable mid (() => k x)) :=
  match reify t with
    | return x => byComputing
    | Parcels.insert parcel, q =>
      match tree with
        | Std.Effect.AlwaysTreeOf.AlwaysCall later =>
          inTableThenTree (() => q (ParcelId world.parcels.length)) (later (ParcelId world.parcels.length)) k { world |
            parcels = world.parcels ++ [parcel]
          }
    | Parcels.find id, q =>
      match tree with
        | Std.Effect.AlwaysTreeOf.AlwaysCall later =>
          inTableThenTree (() => q (world.parcels.get id.value)) (later (world.parcels.get id.value)) k world

--| The sequencing law for every `t`.
theorem inTableThen ∀ (t: () → {Parcels} a) (k: a → {Parcels} b) (world: World):
    inTable world (() => k (t ())) = (let (mid, x) := inTable world t; inTable mid (() => k x)) :=
  inTableThenTree t (Std.Effect.Always.tree (x => Unit) (t ()) (Std.Effect.alwaysUnit (t ()))) k world
