--| The `ToList` interface: a container as the list of its items.
-- Its own small file so the prelude can name it without pulling a container's
-- module in; each container's instance sits beside its `toList` (Option,
-- Array, Set, …), found by the container's type name as `Show`'s are.
-- The item type is the interface's second parameter, which the container
-- determines (docs/proposals/type-former-interfaces.md, option (d1), SW-6037).

--| Types that hold items and can list them: `ToList.toList c` is the items of
--| `c` as a `List item`, in the container's own order. `item` is decided by the
--| container (a `Set Nat` lists `Nat`s, a `Map k v` lists `(k, v)` pairs), so
--| generic code writes `[auto d: ToList c item]` and a caller names only `c`.
--| Each instance's `toList` is the type's own: `Option.toList`, `Set.toList`,
--| `Map.toList`, …, and at a known type `ToList.toList` is that function.
--| `Text` has none: a text turning into `Char`s unasked is more often a slip
--| than intended, so `text.chars` stays explicit.
interface ToList (c: Type) (item: Type) = { toList: c → List item }

--| A list lists itself, so code over `ToList` takes lists too.
instance List.instToList: ToList (List a) a := { toList = xs => xs }
