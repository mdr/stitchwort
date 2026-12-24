namespace Desk

import Std (Nat)
import Kind.Size (width)

type Kind = | Small | Large

def Kind.Size.width: Nat := 2

test "what the type holds comes first" := width == 2
