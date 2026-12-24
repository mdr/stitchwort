import Std (Bytes, Char, List, Nat, Text)

def reps: List Nat := [0, 127, 128, 143, 144, 159, 160, 191, 192, 193, 194, 223, 224, 225, 236, 237, 238, 239, 240, 241, 243, 244, 245, 255]

def class: List Nat := [65, 133, 149, 165, 192, 195, 224, 229, 237, 238, 240, 242, 244, 248]

--| The definition's answer for `xs`, and whether the runner's `toTextLossy` agrees.
def line (xs: List Nat): {IO} () :=
  let codes := (Bytes.decodeLossy xs.length xs).map (.toNat)
  let native := (Bytes.fromNats xs).toTextLossy.toList.map (.toNat)
  IO.print (if native == codes then "${xs} ${codes}" else "${xs} ${codes} NATIVE ${native}")

def main(): {IO} () :=
  line []
  reps.forEach (a =>
    line [a]
    reps.forEach (b =>
      line [a, b]
      reps.forEach (c => line [a, b, c])))
  class.forEach (a => class.forEach (b => class.forEach (c => class.forEach (d => line [a, b, c, d]))))
