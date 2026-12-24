-- expect-error: E-REFL
-- (a) False statements about byte matches: each must be refused.
import Std (Byte, Nat)

def width (byte: Byte): Nat := match byte with
  | 9 => 8
  | 10 | 13 => 0
  | _ => 1

theorem allOne ∀ (byte: Byte): width byte = 1 := match byte with
  | 9 => byComputing
  | _ => byComputing

theorem tenIsNine ∀ (small: 10 < 256): width { value = 10, small } = 8 := byComputing

theorem restIsOne ∀ (byte: Byte): width byte = 1 := byComputing

theorem noByteIsTen ∀ (byte: Byte): byte.value ≠ 10 := match byte with
  | 10 => byComputing
  | _ => byComputing

-- False for 13, whose arm is left out: `h` doesn't rule it out.
theorem onlyTen ∀ (byte: Byte) (h: (width byte == 0) = True): byte.value = 10 := match byte with | 10 => byComputing
