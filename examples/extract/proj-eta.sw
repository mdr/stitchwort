-- A field read on a type that eta gave a `Proj` (SW-1851, SW-5463): `Pair`,
-- `Char` and `Text`, which a backend may represent natively (an object, a
-- number, a string), and the effect and tactic types `Rec`, `SigMap`, `Ring.Env`
-- and `Omega.Env`. The read must give what matching the constructor gives.
-- (The ability types `Fail`, `Abort` and `Emit` have no field to read in
-- source: `E-ABILITY`.) Each read is behind a function, so it stays a `Proj`.
--
-- run: pairFst (1, 2)
-- run: pairSnd (1, 2)
-- run: charCode 'a'
-- run: charCode '\u{1F600}'
-- run: textChars "hi"
-- run: textChars ""
-- run: textChars "a\u{1F600}"
-- run: pairOfChars ('a', "xy")
-- run: mapFst [(1, 2), (3, 4)]
-- run: mapCode ['a', 'b']
-- run: mapChars ["ab", "c"]
-- run: recField 5
-- run: injected 5
-- run: replied 5
-- run: ringNats [1, 2]
-- run: omegaNats [3]
-- The proof-field checks read a field of a native value as the generated
-- code makes it (a `Text` is a string, a `Char` and a `Pair` objects):
-- run: ascii { c = 'a', ok = byComputing }
-- run: ordered { p = (1, 2), ok = byComputing }
-- run: short { t = "ab", ok = byComputing }

import Std (List, Nat, Char, Text, Pair, Effect, Ring, Omega)

export def pairFst (p: Pair Nat Nat): Nat := p.fst

export def pairSnd (p: Pair Nat Nat): Nat := p.snd

export def charCode (c: Char): Nat := c.code

export def textChars (t: Text): List Char := Text.toList t

export def pairOfChars (p: Pair Char Text): List Char := p.snd.chars ++ [p.fst]

export def mapFst (ps: List (Pair Nat Nat)): List Nat := ps.map Pair.fst

export def mapCode (cs: List Char): List Nat := cs.map Char.code

export def mapChars (ts: List Text): List (List Char) := ts.map Text.chars

def recX (r: Effect.Rec Nat): Nat := r.x

export def recField (n: Nat): Nat := recX (Effect.Rec.Recur n)

def inject (m: Effect.SigMap Nat (_ => Nat) Nat (_ => Nat)) (n: Nat): Nat := m.inject n

def reply (m: Effect.SigMap Nat (_ => Nat) Nat (_ => Nat)) (n: Nat): Nat := m.reply n 7

export def injected (n: Nat): Nat := inject (Effect.SigMap.MkSigMap (o => o + 1) (o r => r + o)) n

export def replied (n: Nat): Nat := reply (Effect.SigMap.MkSigMap (o => o + 1) (o r => r + o)) n

def ringEnvNats (e: Ring.Env): List Nat := e.nats

def omegaEnvNats (e: Omega.Env): List Nat := e.nats

export def ringNats (xs: List Nat): List Nat := ringEnvNats (Ring.Env.MkEnv xs [])

export def omegaNats (xs: List Nat): List Nat := omegaEnvNats (Omega.Env.MkEnv xs [])

def isAscii (c: Char): Bool := Char.code c < 128

def isOrdered (p: Pair Nat Nat): Bool := p.fst < p.snd

def isShort (t: Text): Bool := List.length t.chars < 4

type Ascii = { c: Char, ok: isAscii c = True }

type Ordered = { p: Pair Nat Nat, ok: isOrdered p = True }

type Short = { t: Text, ok: isShort t = True }

export def ascii (a: Ascii): Nat := a.c.code

export def ordered (o: Ordered): Nat := o.p.snd

export def short (s: Short): Nat := List.length s.t.chars
