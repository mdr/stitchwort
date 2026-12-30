-- expect-error: E-ARITY
-- `Label` is declared with its fields in brackets, so the braces don't name
-- them: the error gives the pattern that does.
type Shape =
  | Label (text: Text) (size: Nat) (shown: Option Nat)
  | Blank

def shownSize: Shape → Nat
  | Label { size, shown = Some 3, .. } => size
  | _ => 0
