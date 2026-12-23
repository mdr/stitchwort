-- Not proved (finding 1 of ../../proving-a-service.md). Appended after
-- ../parcels-proofs.sw: the same statement as `strangersChangeNothing`, for
-- every request `authenticate` turns away (no header, a header that isn't a
-- bearer token, a token nobody holds).

def caller (request: Request): Option UserId :=
  handle authenticate tokens request with
    | return user => Some user
    | Throw.raise _, _ => None

theorem unknownCallersChangeNothing ∀ (world: World) (request: Request)
    (unknown: caller request = None):
    answer world request = (world, unauthorized.toResponse) ∨ answer world request = (world, notFound.toResponse) :=
  match request.method, request.path with
    | Post, ["parcels"] => Inl cases
    | Get, ["parcels", id] => Inl cases
    | _, _ => Inr byComputing
