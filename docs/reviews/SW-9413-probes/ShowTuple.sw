-- A tuple of three shown by `${…}` and by `eval`.
def triple: (Nat, Text, Nat) := (1, "a", 2)

test "shown as it is written" := "${triple}" == "(1, \"a\", 2)"
