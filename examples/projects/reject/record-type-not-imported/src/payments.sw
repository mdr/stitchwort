-- The type.
namespace A.Payments

type NewPayment = { amount: Nat, currency: Text }

def ask (new: NewPayment): Nat := new.amount

def limited (most: Nat) [auto ok: most ≤ 9]: Nat := most
