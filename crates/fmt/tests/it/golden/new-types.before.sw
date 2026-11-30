-- `new` types (docs/proposals/microtypes-2.md): one line each.
type GuardId=new Nat
type  Seconds = new   Nat   with   literals
type Tagged (a: Type) =
  new a
type Ids = new (List  Nat)
type Minutes = new Nat  with arithmetic
type Metres = new Int with literals ,arithmetic
type Km = new Float with   arithmetic,literals
