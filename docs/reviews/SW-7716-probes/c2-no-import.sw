-- (c) A file that never imports `Bytes` joins two: `Bytes.append` is the
-- core's now.
import Std (IO, Text)

def twice (bytes: Std.Bytes): Std.Bytes := bytes ++ bytes

def main(): {IO} () := IO.print "${(twice "ab".utf8).length} ${(twice "ab".utf8 ++ "c".utf8) == "ababc".utf8}"
