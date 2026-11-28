-- What a convertible lint fix (`1 + 1` to `2`) leaves, in the test
-- lint_fix::a_convertible_fix_moves_only_the_edited_and_what_mentions_them
-- (crates/driver/tests/projects): both formatters keep it as it is.
namespace Numbers

import Std (Nat, Eq)

def limit: Nat := 2

def double: Nat := limit * 2

def other: Nat := 7

theorem doubleIsFour: double = 4 := byComputing

theorem otherIsSeven: other = 7 := byComputing
