--| The types `Byte` and `Bytes`. Their operations, the UTF-8 of a text and
--| the laws are the library's `Bytes` (std/Bytes/Bytes.sw).
-- Loaded with the core, before `IO`: `Host.Wire` carries a `Bytes`. Their
-- instances need `DecEq`, `Ord` and `Show`, so they are core/BytesInstances.sw.

--| A number from 0 to 255: `Byte.wrap 65`. At run time it is the number.
type Byte = { value: Nat, small: value < 256 }

--| A run of bytes. To proofs it is the list of them, and every operation is
--| defined on that list; at run time it is a piece of a shared buffer.
type Bytes = { toList: List Byte }
