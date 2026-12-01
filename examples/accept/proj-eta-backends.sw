-- Reading a field of a type that has eta (`Pair`, `Char`, `Text`, `Rec`,
-- `SigMap`, `Ring.Env`, `Omega.Env`) prints the same on every backend
-- (SW-5463). Each read is behind a function, so it stays a `Proj`.
import Std (Nat, Char, Text, Pair, Effect, Ring, Omega, IO)

def pairFst (p: Pair Nat Nat): Nat := p.fst

def pairSnd (p: Pair Nat Nat): Nat := p.snd

def charCode (c: Char): Nat := c.code

def textChars (t: Text): List Char := Text.toList t

def pairOfChars (p: Pair Char Text): List Char := p.snd.chars ++ [p.fst]

def mapFst (ps: List (Pair Nat Nat)): List Nat := ps.map Pair.fst

def mapCode (cs: List Char): List Nat := cs.map Char.code

def mapChars (ts: List Text): List (List Char) := ts.map Text.chars

def recX (r: Effect.Rec Nat): Nat := r.x

def recField (n: Nat): Nat := recX (Effect.Rec.Recur n)

def inject (m: Effect.SigMap Nat (_ => Nat) Nat (_ => Nat)) (n: Nat): Nat := m.inject n

def reply (m: Effect.SigMap Nat (_ => Nat) Nat (_ => Nat)) (n: Nat): Nat := m.reply n 7

def injected (n: Nat): Nat := inject (Effect.SigMap.MkSigMap (o => o + 1) (o r => r + o)) n

def replied (n: Nat): Nat := reply (Effect.SigMap.MkSigMap (o => o + 1) (o r => r + o)) n

def ringEnvNats (e: Ring.Env): List Nat := e.nats

def omegaEnvNats (e: Omega.Env): List Nat := e.nats

def ringNats (xs: List Nat): List Nat := ringEnvNats (Ring.Env.MkEnv xs [])

def omegaNats (xs: List Nat): List Nat := omegaEnvNats (Omega.Env.MkEnv xs [])

def main(): {IO} () :=
  IO.print
    "${pairFst (1, 2)} ${pairSnd (1, 2)} ${charCode 'a'} ${charCode '\u{1F600}'} ${(textChars "a\u{1F600}").map Char.code} ${(pairOfChars ('a', "xy")).map Char.code} ${mapFst [(1, 2), (3, 4)]} ${mapCode ['a', 'b']} ${(mapChars ["ab", "c"]).map (cs => cs.map Char.code)} ${recField 5} ${injected 5} ${replied 5} ${ringNats [1, 2]} ${omegaNats [3]}"
