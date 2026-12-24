-- expect-error: E-MARK-FIELD
-- Types that hold each other, one of them not marked: the error is at the
-- field that holds it, and the others wait for that without errors of their
-- own.

import Std (Json, List, Option, Text)

@[json]
type Folder = { name: Text, files: List File, link: Option Link }

@[json]
type File = { name: Text, archive: Option Folder }

type Link = { target: Folder }

def out: File → Text := Json.encodeText
