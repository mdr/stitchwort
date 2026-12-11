-- expect-error: E-TERMINATION
-- A lambda applied to a field under a match arm, whose body ignores its
-- variable and uses an outer one: reduced before the kernel sees it
-- (`crates/elab/src/beta_members.rs`), `l |> (t => spin b)` is `spin b`,
-- each variable outside the lambda lowered by one; a wrong one there would
-- turn `b` into a field and accept a loop. (`spin (Fork Tip Tip)` would
-- loop.)
-- Neighbour: clause-lambda-under-arm.sw.
type Bin = | Tip | Fork (left: Bin) (right: Bin)

def spin (b: Bin): Bool := match b with
  | Tip => True
  | Fork l r => l |> (t => spin b)
