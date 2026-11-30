-- `new` types (docs/proposals/microtypes-2.md): one line each.
type GuardId=new Nat
type  Seconds = new   Nat   with   literals
type Tagged (a: Type) =
  new a
type Ids = new (List  Nat)
