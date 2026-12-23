-- A closure holds its environment: `Map.Tree`, the search tree a `Map` is made
-- of, can be a field of the type of its own values.
import Std (Map, Text)

type Term =
  | Literal (value: Nat)
  | Variable (name: Text)
  | Lambda (parameter: Text) (body: Term)
  | Apply (function: Term) (argument: Term)

type Value =
  | Number (value: Nat)
  | Closure (parameter: Text) (body: Term) (env: Map.Tree Text Value)

-- `fuel` bounds the depth of the calls, since a term may loop.
def evaluate: (fuel: Nat) → (env: Map.Tree Text Value) → (term: Term) → Option Value
  | 0, _, _ => None
  | Succ _, _, Literal value => Some (Number value)
  | Succ _, env, Variable name => Map.Tree.get name env
  | Succ _, env, Lambda parameter body => Some (Closure parameter body env)
  | Succ fuel, env, Apply function argument =>
    match (evaluate fuel env function, evaluate fuel env argument) with
      | (Some (Closure parameter body captured), Some value) =>
        evaluate fuel (Map.Tree.insert parameter value captured) body
      | _ => None

-- (λx. λy. x) 1 2
def first: Term := Apply (Apply (Lambda "x" (Lambda "y" (Variable "x"))) (Literal 1)) (Literal 2)

test "a closure remembers its variables" := evaluate 10 Map.Tree.empty first == Some (Number 1)
test "an unbound variable" := evaluate 10 Map.Tree.empty (Variable "x") == None
