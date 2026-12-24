namespace Drive

import Std (Json, List, Text)
import Std.List (length)

@[json]
type Folder = {
  name: Text,
  short: length name.chars ≤ 8,
  files: List File := []
}

test "a folder" :=
  Json.decodeText "{\"name\":\"a\",\"files\":[{\"size\":2,\"archive\":{\"name\":\"b\"}}]}"
    == Ok ({ name = "a", short = byComputing, files = [{ size = 2, some = byComputing, archive = Some b }] }: Folder)

def b: Folder := { name = "b", short = byComputing, files = [] }
