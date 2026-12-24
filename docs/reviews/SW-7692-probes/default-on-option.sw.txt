import Std (Json, Result, List, Text, Option, SafeNat, Nat, Bool)
@[json]
type D = { b: Option Text := Some "dflt", c: Option (Option Text) := Some None }
def out (r: Result D Json.Error): Result (Option Text, Option (Option Text)) Json.Error := r.map (d => (d.b, d.c))
test "write none" := Json.encodeText ({ b = None, c = None }: D) == "?"
test "read absent" := out (Json.decodeText "{}") == Ok (None, None)
test "read null" := out (Json.decodeText "{\"b\":null,\"c\":null}") == Ok (None, None)
test "round" := out (Json.decodeText (Json.encodeText ({ b = None, c = None }: D))) == Ok (None, None)
