-- the user's own List holding the type
import Std (Text, SafeNat, Json)

type List (a: Type) = | Empty | More (x: a) (rest: List a)

@[json]
type T = | Leaf | Node (kids: List T)
