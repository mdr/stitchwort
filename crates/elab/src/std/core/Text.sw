--| `Text`: the type, conversion to and from lists of characters,
--| decidable equality, comparison, and [`Nat.toText`].
-- Loaded with the core: `Text` is pinned by content hash in the JS backend, and
-- the `Show` instances need `Nat.toText` and `Text.compare`
-- (docs/proposals/prelude-slim.md §2.1).

-- Text (docs/proposals/text-and-io.md)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| A sequence of Unicode scalar values. `"héllo"` is a `Text`. Equality and
--| ordering compare the sequence exactly, by scalar value, and length counts
--| scalar values; nothing is normalised, so `"\u{E9}"` and `"e\u{301}"` are
--| different texts. Code that goes through [`Text.toList`] and [`Text.fromList`]
--| and their lemmas, rather than `MkText`, won't depend on the representation.
type Text: Type = | MkText (chars: List Char)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The characters of the text, in order.
def Text.toList: (text: Text) → List Char
  | MkText cs => cs

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The text of the characters, in order; [`Text.toList`] undoes it (`Text.toFromList`).
def Text.fromList (cs: List Char): Text := MkText cs

theorem Text.fromToList ∀ (t: Text): Text.fromList (Text.toList t) = t := match t with | MkText cs => byComputing

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| `a ++ b`: the characters of `a`, then those of `b` (`Text.lengthAppend`).
def Text.append (a b: Text): Text := MkText (List.append (Text.toList a) (Text.toList b))

--| A decision whether two texts are equal, from one on their characters: its
--| test is theirs.
def Text.decEqFrom (a b: Text) (listEq: Decidable (Text.toList a = Text.toList b)): Decidable (a = b) :=
  Decidable.map listEq
    (p =>
      calc a
        _ = Text.fromList (Text.toList a) := (Text.fromToList a).flipped
        _ = Text.fromList (Text.toList b) := Eq.cong Text.fromList p
        _ = b := Text.fromToList b)
    (Eq.cong Text.toList)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| Decides whether two texts are equal, character by character.
def Text.decEq (a b: Text): Decidable (a = b) :=
  Text.decEqFrom a b (List.decEq Char.decEq (Text.toList a) (Text.toList b))

--| Lists of characters compared lexicographically, by scalar value.
def Text.compareChars: (xs: List Char) → (ys: List Char) → Ordering
  | [], [] => Equal
  | [], [_, .._] => Less
  | [_, .._], [] => Greater
  | [x, ..xs], [y, ..ys] => Ordering.andThen (Nat.compare (Char.toNat x) (Char.toNat y)) (Text.compareChars xs ys)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| How `a` compares with `b`, lexicographically by scalar value: `"ab"` is `Less` than `"b"`. (Not JavaScript's order, which compares
--| UTF-16 code units: there, "\u{10000}" sorts before "\u{E000}".)
def Text.compare (a b: Text): Ordering := Text.compareChars (Text.toList a) (Text.toList b)

-- Numbers as text

--| The character of a decimal digit: `Nat.digitChar 7` is `'7'`.
def Nat.digitChar: (digit: Nat) → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

--| The digits of `n` in front of `acc`. `fuel` keeps it structurally
--| recursive; `n + 1` is always enough.
@[tailrec]
def Nat.digitsOnto: (fuel: Nat) → (n: Nat) → (acc: List Char) → List Char
  | Zero, _, acc => acc
  | Succ fuel, n, acc =>
    if Nat.leq n 9 then [Nat.digitChar n, ..acc] else Nat.digitsOnto fuel (n / 10) [Nat.digitChar (n % 10), ..acc]

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The number in decimal, without leading zeros: `Nat.toText 42` is `"42"`.
def Nat.toText (n: Nat): Text := MkText (Nat.digitsOnto (Succ n) n [])
