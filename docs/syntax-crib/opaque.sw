namespace Probe

opaque def secret (n: Nat): Nat := n + 1

def use: Nat := secret 1
