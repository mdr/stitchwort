--| The instances of `Byte` and `Bytes` (core/Bytes.sw): `==`, order,
--| printing and listing, with the definitions those are built from.
-- Loaded with the core because the types are: an instance is found only
-- where its file is loaded, and a program can hold a `Bytes` without
-- importing the library's `Bytes` (std/Bytes/Bytes.sw), which has the rest.

--| Bytes with the same value are equal: their `small` proofs are too, being
--| proofs that a `Bool` is `True` ([`Bool.uniqueEq`]).
theorem Byte.mkExt ∀ (a b: Nat)
    (p: a < 256)
    (e: a = b)
    (q: b < 256):
    ({ value = a, small = p }: Byte) = { value = b, small = q } :=
  let ext :=
    J
      (b' e' => ∀ (q': b' < 256) => ({ value = a, small = p }: Byte) = { value = b', small = q' })
      (q' =>
        J
          (r e'' => ({ value = a, small = p }: Byte) = { value = a, small = r })
          byComputing
          (Bool.uniqueEq (Nat.leq (Succ a) 256) True p q'))
      e
  ext q

--| Bytes with the same value are equal.
theorem Byte.ext ∀ (x y: Byte) (e: x.value = y.value): x = y := match x, y with
  | { value = a, small = p }, { value = b, small = q } => Byte.mkExt a b p e q

--| `==` on bytes: they're equal exactly when their values are.
instance Byte.instDecEq: DecEq Byte := {
  decide = x y =>
    if h: x.value = y.value then Decidable.yes (Byte.ext x y h) else Decidable.no (e => h (Eq.cong (.value) e))
}

--| Bytes in order of their values.
instance Byte.instOrd: Ord Byte := Ord.byKey (.value) Byte.ext

--| As the expression that builds it: `Byte.wrap 65`.
instance Byte.instShow: Show Byte := Show.fromText (byte => "Byte.wrap ${byte.value}")

--| A `Bytes` lists its bytes in order: its `toList` field.
instance Bytes.instToList: ToList Bytes Byte := { toList = Bytes.toList }

--| `Bytes` with the same list are the same.
theorem Bytes.toListInjective ∀ (a b: Bytes) (h: a.toList = b.toList): a = b := match a, b with
  | { toList = xs }, { toList = ys } => Eq.cong (zs => ({ toList = zs }: Bytes)) h

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| Decides whether two runs of bytes are equal, byte by byte.
def Bytes.decEq (a b: Bytes): Decidable (a = b) :=
  if h: a.toList = b.toList then Decidable.yes (Bytes.toListInjective a b h)
  else Decidable.no (e => h (Eq.cong (.toList) e))

--| `==` on bytes: they're equal exactly when their lists are.
instance Bytes.instDecEq: DecEq Bytes := { decide = Bytes.decEq }

--| Bytes in the order of their lists: byte by byte, a prefix first.
-- Written out because a core type declared before `Ord` gets no derived
-- order, as a library file's record does.
instance Bytes.instOrd: Ord Bytes := Ord.byKey (.toList) Bytes.toListInjective

--| As the expression that builds it: `Bytes.fromNats [13, 10]`.
instance Bytes.instShow: Show Bytes :=
  Show.fromText (bytes => Text.append "Bytes.fromNats " (Show.list (byte => Nat.toText byte.value) bytes.toList))
