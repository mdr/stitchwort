-- expect-error: E-UNSOLVED
-- `s` is only in the ability `Store.quietly` handles, and the program never
-- performs it: the program's type settles `s`, as `settled` shows.
namespace Probe

ability Store (s: Type) where
  keep: s → {Store s} ()

def Store.quietly (prog: () → {Store s | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Store.keep _, resume => resume ()

def three: Nat := Store.quietly (() => 3)

def settled: Nat := Store.quietly ((() => 3): () → {Store Nat} Nat)

-- Performed: what is unknown is the list's element type.
def performed: Nat := Store.quietly (() => (Store.keep []; 3))
