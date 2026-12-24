namespace Drive

import Std (Json, Option, SafeNat)

@[json]
type File = { size: SafeNat, some: 0 < size.value, archive: Option Folder }

test "a file" :=
  Json.encodeText ({ size = 1, some = byComputing, archive = Some b }: File)
    == "{\"size\":1,\"archive\":{\"name\":\"b\",\"files\":[]}}"
