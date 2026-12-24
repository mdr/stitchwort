-- `Bytes.append` by name, as a program written before `++` joined `Bytes`
-- has it: checked by the baseline binary, then by SW-7716's on the same
-- cache folder.
namespace Probe.Wire

import Std (Bytes, Byte, IO, Nat)
import Probe.Join (greet)

def crlf: Bytes := Bytes.fromNats [13, 10]

def line (content: Bytes): Bytes := Bytes.append content crlf

def lines (all: List Bytes): Bytes := Bytes.concat (all.map line)

theorem lineLength ∀ (content: Bytes): (line content).length = content.length + 2 := Bytes.lengthAppend content crlf

test "line" := (line (Bytes.fromNats [65])).toNats == [65, 13, 10]

def main(): {IO} () := IO.print "${(lines [Bytes.fromNats [65], greet "b" |> .utf8]).toNats}"
