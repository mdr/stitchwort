-- expect-error: E-UNIVERSE
-- `Unit` is the proposition that is true. A function that answers nothing of
-- interest has the result `()`.
import Std (IO, Unit)

def greet: {IO} Unit := IO.println "hello"
