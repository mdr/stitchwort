-- Adds `Barcode.extra` to Scanner's alias, in a namespace `Till` can't see.
namespace Scanner.Spec

import Scanner (Barcode)

def Barcode.extra (barcode: Barcode): Nat := barcode.length
