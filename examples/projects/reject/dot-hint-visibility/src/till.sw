namespace Till

import Scanner (Stripe, Barcode)

def joinedExtra (barcodes: List Barcode): Nat := barcodes.concat.extra
