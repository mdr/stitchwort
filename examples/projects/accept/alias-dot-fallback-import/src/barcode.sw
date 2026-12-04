-- An alias for a list, with functions in its own namespace.
namespace Scanner

type Stripe = | Thin | Wide

type Barcode = List Stripe

def Barcode.width (barcode: Barcode): Nat := barcode.length

def Barcode.label (barcode: Barcode): Text := "scanner"
