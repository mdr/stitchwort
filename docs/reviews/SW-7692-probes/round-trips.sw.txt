import Std (Bool, Int, Json, List, Nat, Option, Result, SafeNat, Text, byDecision)

def rt [auto c: Json.Codec a] (v: a): Text :=
  match (Json.decodeText (Json.encodeText v): Result a Json.Error) with
    | Ok w => Json.encodeText v ++ " => " ++ Json.encodeText w
    | Err e => Json.encodeText v ++ " => ERR " ++ e.message

@[json]
type O3 = { x: Option (Option (Option Text)) }
test "o3 a" := rt ({ x = Some None }: O3) == "?"
test "o3 b" := rt ({ x = Some (Some None) }: O3) == "?"
test "o3 c" := rt ({ x = None }: O3) == "?"

@[json]
type LO = { xs: List (Option (Option Text)), ys: List (Option Text) }
test "lo" := rt ({ xs = [None, Some None, Some (Some "a")], ys = [None, Some "b"] }: LO) == "?"
test "lo read" := (Json.decodeText "{\"xs\":[null],\"ys\":[]}": Result LO Json.Error).map (v => v.xs) == Ok [Some None]

-- recursion through Option (Option T) and List (Option T), List (List T)
@[json]
type R =
  | Stop
  | Go (a: Option (Option R)) (b: List (Option R)) (c: List (List R)) (d: R)

test "r1" := rt (Go None [] [] Stop) == "?"
test "r2" := rt (Go (Some None) [None, Some Stop] [[], [Stop]] Stop) == "?"
test "r3" := rt (Go (Some (Some Stop)) [] [[Stop, Stop], []] (Go None [None] [] Stop)) == "?"
test "r read" := (Json.decodeText "{\"tag\":\"Go\",\"a\":null,\"b\":[null],\"c\":[],\"d\":{\"tag\":\"Stop\"}}": Result R Json.Error).map Json.encodeText == Ok "?"

-- brace constructors, unnamed fields, same field names in two ctors
@[json]
type Shape =
  | Circle { radius: SafeNat }
  | Rect { w: SafeNat, h: SafeNat }
  | Sq (w: SafeNat)
  | Dot

test "s1" := rt (Circle { radius = 1 }) == "?"
test "s2" := rt (Rect { w = 1, h = 2 }) == "?"
test "s3" := rt (Sq 3) == "?"
test "s4" := rt Dot == "?"
test "s wrong tag fields" := (Json.decodeText "{\"tag\":\"Sq\",\"w\":1,\"h\":2,\"radius\":5}": Result Shape Json.Error).map Json.encodeText == Ok "?"
test "s no tag" := (Json.decodeText "{\"w\":1}": Result Shape Json.Error).map Json.encodeText == Ok "?"
test "s bad tag" := (Json.decodeText "{\"tag\":\"Nope\"}": Result Shape Json.Error).map Json.encodeText == Ok "?"
test "s tag twice" := (Json.decodeText "{\"tag\":\"Dot\",\"tag\":\"Sq\",\"w\":1}": Result Shape Json.Error).map Json.encodeText == Ok "?"

-- params
@[json]
type Pair (a: Type) (b: Type) = { fst: a, snd: b, more: Option (Pair a b) }
test "pair" := rt ({ fst = "x", snd = (2: SafeNat), more = Some { fst = "y", snd = 3, more = None } }: Pair Text SafeNat) == "?"
test "pair nested" := rt ({ fst = ({ fst = "i", snd = True, more = Some { fst = "j", snd = False, more = None } }: Pair Text Bool), snd = (2: SafeNat), more = Some { fst = { fst = "k", snd = True, more = None }, snd = 3, more = None } }: Pair (Pair Text Bool) SafeNat) == "?"
test "outline" := Json.outline (Pair (Pair Text Bool) SafeNat) == "?"

-- defaults
@[json]
type D = { a: SafeNat := 7, b: Option Text := Some "dflt", c: List Text := ["z"] }
test "d empty" := (Json.decodeText "{}": Result D Json.Error).map Json.encodeText == Ok "?"
test "d none" := rt ({ a = 1, b = None, c = [] }: D) == "?"
test "d null" := (Json.decodeText "{\"b\":null,\"a\":null}": Result D Json.Error).map Json.encodeText == Ok "?"

-- new type of a new type, of option, of list
@[json]
type Id = new SafeNat
@[json]
type Id2 = new Id
@[json]
type MaybeId = new (Option Id)
@[json]
type H = { m: MaybeId, n: Option MaybeId, i: Id2 }
test "h1" := rt ({ m = MaybeId None, n = None, i = Id2 (Id 4) }: H) == "?"
test "h2" := rt ({ m = MaybeId None, n = Some (MaybeId None), i = Id2 (Id 4) }: H) == "?"
test "h3" := rt ({ m = MaybeId (Some (Id 1)), n = Some (MaybeId (Some (Id 2))), i = Id2 (Id 4) }: H) == "?"
