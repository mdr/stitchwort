-- expect-error: E-UNKNOWN-NAME
namespace Probe

def comp: Nat -> Nat := Function.compose (n => n + 1) (n => n + 2)
