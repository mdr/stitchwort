namespace Till
import Scanner (Stripe, Barcode)
import Printer (Label)

def joinedWidth (barcodes: List Barcode): Nat := barcodes.concat.width
