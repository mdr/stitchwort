namespace Uses

import Counts (Pair as Couple, Shape as Figure, Small as Tiny)
import Std (List, Nat)

def read (couple: Couple): Nat := couple.third

def changed (couple: Couple): Couple := { couple | third = 3 }

def extra: Couple := { first = 1, third = 3 }

def short: Couple := { first = 1 }

def matched (couple: Couple): Nat := match couple with | { first, third } => first

def unproved (n: Nat): Tiny := { size = n }

def shared (figure: Figure): Nat := figure.radius

def made (numbers: List Nat): List Couple := numbers.map Couple
