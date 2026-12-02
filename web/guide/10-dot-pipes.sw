-- `x.f y` calls `T.f` with `x` as its first argument, so a function
-- defined for a type, taking that type first, reads like a method.
type Person = { name: Text, age: Nat }

def Person.greet (p: Person) (greeting: Text): Text := greeting ++ ", " ++ p.name

def people: List Person := [{ name = "Ann", age = 30 }, { name = "Bo", age = 4 }]

-- `.name` on its own is a section: the function `p => p.name`.
def names: List Text := people.map .name

-- `|>` feeds the left side in as the first argument, so pipelines read
-- top to bottom.
def totalAge: Nat := people |> .map .age |> .sum

def greetings: List Text := people.map (.greet "Hi")

-- A function's namespace is `Function`: `f.uncurry` takes `f`'s two
-- arguments as a pair.
def replies: List Text := people.zip ["Hi", "Bye"] |> .map Person.greet.uncurry

test "names" := names == ["Ann", "Bo"]
test "total" := totalAge == 34
test "method call" := { name = "Cy", age = 1 }.greet "Hi" == "Hi, Cy"
test "greetings" := greetings == ["Hi, Ann", "Hi, Bo"]
test "replies" := replies == ["Hi, Ann", "Bye, Bo"]
