-- `Entropy.system` and the host operation under it, `entropy.bytes`: the
-- lengths asked for or nothing, never the same bytes twice, and nothing
-- for an argument that isn't a count from 0 to 1,024.
namespace EntropyProbe

import Std (Bytes, Entropy, Host, IO, Int, List, Nat, Option, Text)

def shape (wire: Host.Wire): Text := match wire with
  | Host.Wire.Bytes bytes => "Bytes of ${bytes.length}"
  | Host.Wire.Absent => "Absent"
  | _ => "something else"

def main (): {IO} () :=
  let sizes := [0, 1, 18, 1024, 1025, 65537, 18446744073709551616].map (count =>
    Entropy.system (() => (Entropy.bytes count).map (.length)))
  IO.print "lengths: ${sizes}"
  let a := Entropy.system (() => Entropy.bytes 18)
  let b := Entropy.system (() => Entropy.bytes 18)
  IO.print "two draws the same: ${a == b}, all zero: ${a == Some (Bytes.fromNats (List.replicate 18 0))}"
  let pair := Entropy.system (() => (Entropy.bytes 18, Entropy.bytes 18))
  IO.print "two draws under one handler the same: ${pair.fst == pair.snd}"
  IO.print "host, absent: ${shape (IO.host ("entropy.bytes", Host.Wire.Absent))}"
  IO.print "host, -1: ${shape (IO.host ("entropy.bytes", Host.Wire.Number (0 - 1)))}"
