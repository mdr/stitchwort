-- A record with a computation nested inside a field is accepted, whether or
-- not it gets a generated `T.ext` (SW-7182, after SW-7178).
import Std (Effect)

type Prog = Effect.Comp Effect.NoOp Effect.NoRes Nat

-- A type alias for a computation is one too: no `T.ext`, and no error.
type InAlias = { prog: Prog }

type InList = { progs: List Prog }

type InOption = { maybeProg: Option Prog }

type InPair = { pair: (Prog, Nat) }

type InFunction = { step: Nat → Prog }

type Wrapper = | Wrap (prog: Prog)

type InWrapper = { wrapped: Wrapper }

def aliasProg (holder: InAlias): Prog := holder.prog

def listLength (holder: InList): Nat := holder.progs.length

def optionIsSome (holder: InOption): Bool := holder.maybeProg.isSome

def pairSecond (holder: InPair): Nat := holder.pair.snd

def stepOf (holder: InFunction) (n: Nat): Prog := holder.step n

def wrappedOf (holder: InWrapper): Wrapper := holder.wrapped
