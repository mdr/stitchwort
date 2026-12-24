"""Writes a match on a Byte with one arm for each of N values.
usage: a2-arms.py N rest|norest|dup > file.sw
rest: a `_` arm after them; norest: none; dup: the arm for 7 twice."""
import sys
n, mode = int(sys.argv[1]), sys.argv[2]
print("import Std (Byte, Bytes, IO, List, Nat)\n")
print("def code (byte: Byte): Nat := match byte with")
for i in range(n):
    print(f"  | {i} => {i * 3 + 1}")
    if mode == "dup" and i == 7:
        print("  | 7 => 5")
if mode != "norest":
    print("  | _ => 0")
print("""
def expected (n: Nat): Nat := if n < %d then n * 3 + 1 else 0

def wrong: List Nat := (List.range 0 256).filter (n => code (Byte.wrap n) != expected n)

test "every byte goes to its own arm" := wrong == []

theorem codeOfLast ∀ (small: %d < 256): code { value = %d, small } = %d := byComputing

def main(): {IO} () := IO.print "${wrong} ${code (Byte.wrap %d)} ${code (Byte.wrap 255)}"
""" % (n, n - 1, n - 1, (n - 1) * 3 + 1, n - 1))
