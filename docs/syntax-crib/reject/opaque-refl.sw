-- expect-error: E-REFL
namespace Probe

opaque def secret (n: Nat): Nat := n + 1

theorem t: secret 1 = 2 := byComputing
