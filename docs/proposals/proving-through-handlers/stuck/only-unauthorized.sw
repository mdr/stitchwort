-- What `authenticate` throws is always `unauthorized`. The proof goes inside
-- the helper, past its text pattern `"Bearer " ++ token`, which tests the
-- header a character at a time. Unproved when the paper was written; `cases`
-- does it since SW-7731. Appended after ../handlers-proofs.sw.

theorem onlyUnauthorized ∀ (request: Request) (error: ApiError)
    (turnedAway: whoIs request = Err error):
    error = unauthorized :=
  cases
