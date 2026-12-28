-- A `new` type over a proposition is a one-field record that holds a proof.
-- There is no value to show, so it prints as its constructor's name, and any
-- two of one type are equal.
type Small (n: Nat) = new (n < 3)
type Known (p: Prop) = new p

def two: Small 2 := Small byComputing

theorem Small.bound ∀ [n: Nat] (s: Small n): n < 3 := s.value

test "text" := "${two}" == "Small"
test "in a list, as written" := "${[two]}" == "[Small]"
test "equal" := two == Small byComputing
test "none is before another" := !(two < two)

def main(): {IO} () := IO.print "${two} ${[two, two]}"
