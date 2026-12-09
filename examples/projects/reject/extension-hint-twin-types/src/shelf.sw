-- A second type called `Barcode`.
namespace Shelf

type Barcode = | Label (row: Nat) (column: Nat)
