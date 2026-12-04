namespace Scanner

type Stripe = | Thin | Wide

type Barcode = List Stripe

def Barcode.width (barcode: Barcode): Nat := barcode.length
