-- One very long line, made at run time: N characters (the argument).
namespace Probe

import Std (Char, IO, List, Map, Nat, Text)

def escapeAll: List Char → List Char
  | [] => []
  | ['<', ..rest] => "&lt;".toList ++ escapeAll rest
  | [c, ..rest] => [c, ..escapeAll rest]

def main(): {IO} () :=
  let n := IO.args().head |> .flatMap Text.toNat |> .getOrElse 1000
  let line := "a<\u{1f600} ".repeat n
  IO.print "${line.length} ${line.lines.length} ${line.words.length} ${line.utf8Length}"
  let escaped := Text.fromList (escapeAll line.toList)
  IO.print "${escaped.length} ${escaped.toList.reverse.head} ${(escaped.replace "&lt;" "<") == line}"
  IO.print
    "${(line.split '<').length} ${(line.splitOn "\u{1f600} ").length} ${line.reverse.take 5} ${line.toList.toSet.size}"
  IO.print
    "${line.toList.foldLeft 0 (sum c => (sum * 31 + c.toNat) % 1000003)} ${line.contains "aa"} ${line.toList.sort.take 2}"
  IO.print "${line.toList.groupBy (c => c) |> .toList |> .map (group => group.snd.length)}"
