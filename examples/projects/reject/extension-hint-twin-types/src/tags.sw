-- Adds `Barcode.extra` to Scanner's `Barcode`: what `Till` should import.
namespace Tags

import Scanner (Barcode, Code)

def Barcode.extra (barcode: Barcode): Nat := match barcode with | Code digits => digits
