-- What `Files` makes of an odd folder: `run files-odd.sw -- FOLDER`, which has
-- to hold what the shell lines in the report put there.
namespace Probe

import Std (Files, IO, List, Path, Text)

def main(): {IO} () := Files.onDisk (() =>
  let folder := IO.args().head |> .getOrElse "." |> .toPath
  IO.print "${Files.list folder}"
  ["latin1.txt", "bom.txt", "none.txt", "sub", "sub/", "link", "loop", "fifo", "secret", "a\nb", "", ".", "..", "../x",
    "sub/../bom.txt"].forEach
    (name =>
      let path := folder.child name
      IO.print "${[name]} ${path.show} ${Files.read path}"
      IO.print "${Files.info path}")
  IO.print
    "${Files.write (folder.child "sub", "x")} ${Files.write (folder.child "link", "new")} ${Files.write (folder.child "secret", "x")}"
  IO.print
    "${Files.write (folder.child "no/x", "x")} ${Files.write ("".toPath, "x")} ${Files.write (folder.child "nul\u{0}x", "x")}"
  IO.print
    "${Files.write (folder.child (Text.repeat "n" 300), "x")} ${Files.read (folder.child "bom.txt")} ${Files.info (folder.child "link")}"
  IO.print "${Files.write ("/".toPath, "x")} ${Files.write ("${folder.show}/t/".toPath, "x")}"
  IO.print
    "${Files.list "".toPath |> .map .length} ${Files.list (folder.child "bom.txt")} ${Files.list (folder.child "none")}")
