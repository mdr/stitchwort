-- expect-error: E-POSITIVITY
-- A closure holds its environment, a map of values. A `Map` is a quotient,
-- which the type of its values can't be recursive through; the message names
-- `Map.Tree`, which can.
import Std (Map, Text)

type Value = | Number (value: Nat) | Closure (env: Map Text Value)
