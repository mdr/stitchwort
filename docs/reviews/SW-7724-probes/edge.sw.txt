import Std (Bytes, Byte, List, Nat, Text)

def big: Bytes := Bytes.fromNats (List.replicate 20000 255)

def main(): {IO} () :=
  IO.print "${Bytes.empty.toTextLossy.length} ${(Bytes.empty.slice 3 9).toTextLossy.length}"
  -- a piece that starts part-way through a character, and ends part-way
  IO.print "${("a€b😀c".utf8.slice 2 8).toTextLossy.toList.map (.toNat)} ${Bytes.decodeLossy 6 ("a€b😀c".utf8.toNats.drop 2 |> .take 6)  |> .map (.toNat)}"
  IO.print "${big.toTextLossy.length} ${big.toTextLossy.utf8.length}"
