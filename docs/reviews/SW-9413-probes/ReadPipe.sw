-- stitchwort run ReadPipe.sw -- <(echo hello)
-- echo hello | stitchwort run ReadPipe.sw -- /dev/stdin
import Std (Files, IO, List)

def main(): {IO} () := match IO.args() with
  | [name] =>
    match Files.onDisk (() => Files.read name.toPath) with
      | Ok text => IO.print text
      | Err why => IO.printError "${why}"
  | _ => IO.printError "one name"
