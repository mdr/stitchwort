-- (a) `match` on a `Byte` in proofs: the goal is refined to the arm's number.
import Std (Byte, Nat)

def isBreak: Byte → Bool := matches | 10 | 13

def width (byte: Byte): Nat := match byte with
  | 9 => 8
  | 10 | 13 => 0
  | _ => 1

theorem widthSmall ∀ (byte: Byte): width byte ≤ 8 := match byte with
  | 9 => byComputing
  | 10 | 13 => byComputing
  | { value = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _))))))))))))), .. } =>
    byComputing
  | { value = (0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 11 | 12), .. } => byComputing

-- The arms left out are the ones `h` rules out.
theorem isBreakOfBreak ∀ (byte: Byte) (h: (width byte == 0) = True): isBreak byte = True := match byte with
  | 10 | 13 => byComputing
  | 9 => h
