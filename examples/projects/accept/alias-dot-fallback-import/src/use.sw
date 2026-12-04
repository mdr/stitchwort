-- `barcodes.concat` is a `List Stripe`: `.width` finds the imported
-- `Barcode.width`, and `.label` this namespace's own `Strip.label` over the
-- imported `Barcode.label`.
namespace Till
import Scanner (Stripe, Barcode)

type Strip = List Stripe

def Strip.label (strip: Strip): Text := "till"

def joinedWidth (barcodes: List Barcode): Nat := barcodes.concat.width

def joinedLabel (barcodes: List Barcode): Text := barcodes.concat.label

test "imported alias" := joinedWidth [[Thin], [Wide, Thin]] == 3
test "own namespace wins" := joinedLabel [[Thin]] == "till"
