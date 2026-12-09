-- Adds `Barcode.extra` to Shelf's `Barcode`, not Scanner's.
namespace Shelf.Spec

import Shelf (Barcode, Label)

def Barcode.extra (barcode: Barcode): Nat := match barcode with | Label row column => row + column
