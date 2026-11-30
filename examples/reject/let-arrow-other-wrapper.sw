-- expect-error: E-BIND-END
-- A block that reads a `Result` with `<-` gives a `Result`, so it can't end
-- in `Some`.
def next (r: Result Nat Text): Result Nat Text :=
  let x <- r
  Some (x + 1)
