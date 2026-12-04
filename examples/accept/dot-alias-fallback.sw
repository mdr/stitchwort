-- Where a value's type doesn't mention an alias but is it, dot notation finds
-- the alias's function once the type's own namespaces have nothing
-- (D3941, docs/proposals/alias-dot-lookup.md): `barcodes.concat` is a
-- `List Stripe`, so `.width` finds `Barcode.width`. The call is the prefix
-- form, `Barcode.width barcodes.concat`. Imported aliases and ambiguity are
-- in examples/projects/accept/alias-dot-fallback-import and
-- examples/projects/reject/alias-dot-fallback-ambiguous.

type Stripe = | Thin | Wide

type Barcode = List Stripe

def Barcode.width (barcode: Barcode): Nat := barcode.length

-- After generic list functions, whose results lose the alias.
def joined (barcodes: List Barcode): Nat := barcodes.concat.width

def flipped (barcode: Barcode): Nat := barcode.reverse.width

def doubled (barcode: Barcode): Nat := (barcode ++ barcode).width

-- A method section and a pipe.
def sectioned (barcodes: List (List Stripe)): List Nat := barcodes.map .width

def piped (stripes: List Stripe): Nat := stripes |> .width

-- A generic alias: `a` is solved from the value's type.
type Grid (a: Type) = List (List a)

def Grid.cells (grid: Grid a): Nat := grid.map .length |> .sum

def cellCount (rows: List (List Nat)): Nat := rows.cells

-- A function type's alias.
def Check: Type := Nat -> Bool

def Check.negated (check: Check) (n: Nat): Bool := !(check n)

def isZero (n: Nat): Bool := n == 0

-- An element type not known yet: `.width` waits until the next line says
-- what `stripes` holds, rather than choose an alias that would settle it.
def settled: Nat :=
  let stripes := []
  let width := stripes.width
  let typed: List Stripe := stripes
  width + typed.length

test "concat" := joined [[Thin], [Wide, Thin]] == 3
test "reverse" := flipped [Thin, Wide] == 2
test "append" := doubled [Thin] == 2
test "section" := sectioned [[Thin], []] == [1, 0]
test "pipe" := piped [Wide] == 1
test "generic" := cellCount [[1, 2], [3]] == 3
test "function" := isZero.negated 3
test "settled" := settled == 0
