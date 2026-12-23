-- Not proved: what `authenticate` throws is always `unauthorized`. The proof
-- has to go inside the helper, past its text pattern `"Bearer " ++ token`,
-- which tests the header a character at a time; `cases` stops at a `match`
-- it can't name. Appended after ../handlers-proofs.sw.

theorem onlyUnauthorized ∀ (request: Request) (error: ApiError)
    (turnedAway: whoIs request = Err error):
    error = unauthorized :=
  cases
