namespace Counts

type Voter = new Nat

def double (n: Nat): Nat := n + n

abstract type Hidden = new Nat

def Hidden.of (n: Nat): Hidden := Hidden n
