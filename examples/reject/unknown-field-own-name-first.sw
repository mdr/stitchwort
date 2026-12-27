-- expect-error: E-UNKNOWN-FIELD
-- `List` has a `joinWith`, so that is offered for `.join`. `Block.join` takes
-- a list too, but one of blocks: it isn't offered for these names.
import Std (List, Text)

type Block = { text: Text }

def Block.join (blocks: List Block) (between: Text): Text := blocks.map .text |> .joinWith between

def shown (names: List Text): Text := names.join "; "
