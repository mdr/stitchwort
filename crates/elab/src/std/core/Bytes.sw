--| The types `Byte` and `Bytes`. Their operations, the UTF-8 of a text and
--| the laws are the library's `Bytes` (std/Bytes/Bytes.sw).
-- Loaded with the core, before `IO`: `Host.Wire` carries a `Bytes`. Their
-- instances need `DecEq`, `Ord` and `Show`, so they are core/BytesInstances.sw.
-- `Bytes.append` is here because `a ++ b` on two `Bytes` is a call of it, and
-- a program can hold a `Bytes` without importing the library's `Bytes`.

--| A number from 0 to 255: `Byte.wrap 65`. At run time it is the number.
type Byte = { value: Nat, small: value < 256 }

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| A run of bytes. To proofs it is the list of them, and every operation is
--| defined on that list; at run time it is a piece of a shared buffer.
type Bytes = { toList: List Byte }

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The bytes of `bytes`, then those of `other`: one new buffer. `bytes ++
--| other` is this call. To join many pieces use `Bytes.concat`, which copies
--| each once.
def Bytes.append (bytes other: Bytes): Bytes := { toList = List.append bytes.toList other.toList }
