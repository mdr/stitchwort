-- expect-error: E-INSTANCE-NONE
-- Converting a type that isn't marked: the note says to mark it.
import Std (Json, Text)

type Plain = { name: Text }

def sample: Text := Json.encodeText ({ name = "a" }: Plain)
