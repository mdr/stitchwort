-- A `new` type's name is its constructor's too. Applied where a type is
-- written, it is the type, so a lowercase argument is bound as a type
-- parameter, as for any type (SW-7679).
namespace Wrapped
import Std (Nat, List)

type Checked (a: Type) = new a

abstract type Verified (a: Type) = new a

def Checked.again (checked: Checked a): Checked a := checked

def Verified.of (x: a): Verified a := Verified x

def Verified.all (items: List (Verified a)): List (Verified a) := items

test "the constructor still builds" := (Checked 3).again == Checked 3
