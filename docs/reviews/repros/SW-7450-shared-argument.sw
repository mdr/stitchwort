-- SW-7450 review, F1: the goal holds `ignore True t`, which steps at once to
-- `0`, where `t` is a tree of 2^40 nodes that shares its parts. Read back
-- folded, the kernel forces the call and drops `t` (0.2 ms); read back as
-- written it writes `t` out, over the limit on a term's size. SW-7450's
-- first version refused this with E-RESOURCE; now the kernel reads such a
-- goal back folded instead, so it checks.

namespace Probe

type V (a: Type): Nat → Type = | N: V a 0 | C (x: a) (xs: V a n): V a (Succ n)

type T = | Leaf | Node (l: T) (r: T)

def ignore: Bool -> T -> Nat
  | True, t => 0
  | False, t => 1

type Big (k: Nat) = | MkBig (n: Nat)

def base (k: Nat): Big k := MkBig 0

def pick (v: Bool): Big ((v1 => (v2 => (v3 => (v4 => (v5 => (v6 => (v7 => (v8 => (v9 => (v10 => (v11 => (v12 => (v13 => (v14 => (v15 => (v16 => (v17 => (v18 => (v19 => (v20 => (v21 => (v22 => (v23 => (v24 => (v25 => (v26 => (v27 => (v28 => (v29 => (v30 => (v31 => (v32 => (v33 => (v34 => (v35 => (v36 => (v37 => (v38 => (v39 => (v40 => ignore True v40) (Node v39 v39)) (Node v38 v38)) (Node v37 v37)) (Node v36 v36)) (Node v35 v35)) (Node v34 v34)) (Node v33 v33)) (Node v32 v32)) (Node v31 v31)) (Node v30 v30)) (Node v29 v29)) (Node v28 v28)) (Node v27 v27)) (Node v26 v26)) (Node v25 v25)) (Node v24 v24)) (Node v23 v23)) (Node v22 v22)) (Node v21 v21)) (Node v20 v20)) (Node v19 v19)) (Node v18 v18)) (Node v17 v17)) (Node v16 v16)) (Node v15 v15)) (Node v14 v14)) (Node v13 v13)) (Node v12 v12)) (Node v11 v11)) (Node v10 v10)) (Node v9 v9)) (Node v8 v8)) (Node v7 v7)) (Node v6 v6)) (Node v5 v5)) (Node v4 v4)) (Node v3 v3)) (Node v2 v2)) (Node v1 v1)) (Node Leaf Leaf)) := match v with
  | True => base 0
  | False => base 0

