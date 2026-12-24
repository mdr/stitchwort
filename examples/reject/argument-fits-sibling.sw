-- expect-error: E-TYPE-MISMATCH
-- An argument of the wrong type that another way to make the same thing
-- takes at that place: the error names it (SW-7946).

import Std (Fail, Http, Int, Text, Throw)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Method (Get)

def respond (request: Request): {Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Get (Path.from "total") (() => Http.ok "3")] request

type Metres = { length: Nat }
type Feet = { length: Nat }
type Fence = { name: Text, metres: Nat }

def Fence.ofMetres (name: Text) (m: Metres): Fence := { name, metres = m.length }
def Fence.ofFeet (name: Text) (f: Feet): Fence := { name, metres = f.length / 3 }

def short (f: Feet): Fence := Fence.ofMetres "short" f

-- Not for a function that only happens to be in the same namespace.
def Fence.posts (fence: Fence) (m: Metres): Nat := fence.metres / m.length
def Fence.rails (fence: Fence) (f: Feet): Nat := fence.metres * 3 / f.length

def count (fence: Fence) (f: Feet): Nat := fence.posts f

-- Nor for an operation on the type, which takes what it returns: `Int.pow`
-- is no other way to write `Int.mul`, nor `Text.take` to write `Text.append`.
def scaled (i: Int) (n: Nat): Int := Int.mul i n

def longer (t: Text) (n: Nat): Text := Text.append t n
