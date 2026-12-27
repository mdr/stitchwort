-- expect-error: E-CASES-BUDGET
-- Nothing proves `rule ys`, whatever is split. The first case shows that, and
-- the splits for the second half then make too many cases: the error names
-- the part before it says so.
import Std (Bool, List, Nat)

def mix (a b c d e f g: Bool): Bool := Bool.xor a (Bool.xor b (Bool.xor c (Bool.xor d (Bool.xor e (Bool.xor f g)))))

theorem both (rule: List Nat → Prop) (xs ys: List Nat) (before: rule xs) (a b c d e f g: Bool):
    rule ys ∧ mix a b c d e f g = mix g f e d c b a := cases
