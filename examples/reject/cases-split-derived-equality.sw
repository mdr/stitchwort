-- expect-error: E-CASES
-- The split `cases` made on a derived `==` is shown as the test the source
-- writes, `X == shape.ends.one`, not as the position test it computes to
-- (`Nat.equal 0 (Dir.%tag shape.ends.one)`).
import Std (Nat)

type Dir = | X | Y | Z

type Ends = { one: Dir, two: Dir }

type Shape = { ends: Ends }

def pick (a: Dir) (shape: Shape): Nat := if a == shape.ends.one then 1 else 2

theorem pickX (shape: Shape): pick X shape = 3 := cases
