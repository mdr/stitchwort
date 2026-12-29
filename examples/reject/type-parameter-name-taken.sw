-- expect-error: E-NOT-A-TYPE
-- `args` is an operation of `IO`, imported here, so in a type's declaration it
-- doesn't stand for any type: the errors say that the name is taken.
import Std (IO, List)

type Bare = { value: args }

type Many = | One (values: List args) | None

def firstArgument (): {IO} List Text := args ()
