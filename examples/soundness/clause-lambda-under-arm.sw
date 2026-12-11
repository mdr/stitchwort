-- expect-error: E-TERMINATION
-- A lambda applied to the matched value itself, from under a match arm's
-- binders: reduced before the kernel sees it
-- (`crates/elab/src/beta_members.rs`), `b |> (t => spin t)` is `spin b`,
-- with `b` the parameter, not one of the arm's fields `l` and `r`; a wrong
-- shift there would turn it into `spin l` and accept a loop. (`spin (Fork
-- Tip Tip)` would loop.)
-- Neighbour: clause-lambda-under-arm-outer.sw.
type Bin = | Tip | Fork (left: Bin) (right: Bin)

def spin (b: Bin): Bool := match b with
  | Tip => True
  | Fork l r => b |> (t => spin t)
