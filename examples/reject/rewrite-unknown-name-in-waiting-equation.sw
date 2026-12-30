-- expect-error: E-UNKNOWN-FIELD
-- An unknown name in the equation a `rewrite` states, inside a `let`'s
-- lambda whose parameter type isn't known yet, is an ordinary unknown-name
-- error. The elaborator tries the body more than one way and undoes the
-- attempt that met the name; a note kept on an unknown made before it, naming
-- one made inside it, used to outlive the undo and panic when the waiting
-- `Add` instance was tried again (SW-7137).
import Std (Eq, Int, List, Nat)

def split (xs ys: List Nat) (h: Nat → Int): List.sumBy (xs ++ ys) h = List.sumBy xs h + List.sumBy ys h :=
  let f := g => (rewrite List.sumByAppend xs ys g: List.sumBy (xs ++ ys) g = Add.add (List.sumBy xs g) (List.xs ys g))
  f h
