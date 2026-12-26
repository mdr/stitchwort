-- expect-error: E-UNKNOWN-NAME

-- Every name a declaration writes that nothing in scope has is reported,
-- each once (SW-7919): in the signature, and in a body whose signature
-- can't be read. Not a name that is bound where it is written (`fits`,
-- `rest`), one the signature is generalised over (`a`), or another
-- declaration with an error (`total`).

import Std (List, Nat, Option)

def total (xs: List Nat): Nat := doubled (summed xs) + doubled nowhere

def typed (x: Naat) (y: Texxt): Nat := measured x + total [1]

def first (xs: List a): Option a :=
  match fits: xs with
    | [] => nothing fits
    | [x, ..rest] => chosen x rest (Lists.length rest) fits
