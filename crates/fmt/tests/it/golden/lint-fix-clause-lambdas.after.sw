-- What `stitchwort lint --fix` makes of two clause-lambda lints (the test
-- lint_fix::the_fixed_file_is_the_golden_and_formats_as_both_formatters_do in
-- crates/cli/tests/tools): only the fixed declarations are formatted.
namespace Fixes

import Std (List, Nat, Bool)

type Op = | Add | Multiply

def costs (operators: List Op): List Nat :=
  operators.map (match
    | Add => 1
    | Multiply => 2)

def adds (operators: List Op): List Op := operators.filter (matches | Add)

def total (operators: List Op): Nat := (costs operators).sum
