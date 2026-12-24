-- expect-error: E-MARK-FIELD
-- `Folder` holds `Link`, whose codec by hand uses that of `File`, which holds
-- `Folder`: a mark isn't made together with an instance written by hand.

import Std (Json, List, Option, Text)

@[json]
type Folder = { name: Text, link: Option Link }

@[json]
type File = { folders: List Folder }

type Link = { target: File }

instance Link.json: Json.Codec Link :=
  let file: Std.Described File := Json.Codec.described
  {
    described = {
      shape = file.shape,
      toData = link => file.toData link.target,
      fromData = data => (file.fromData data).map (target => { target })
    }
  }
