namespace Printer
import Scanner (Stripe)

type Label = List Stripe

def Label.width (label: Label): Nat := 2 * label.length
