-- expect-error: E-DUPLICATE
-- A function that names an ability in its own result and adds what its
-- argument performs (`{Log | e}`) can't be given an argument that performs
-- that ability too: the note says which argument brought the second one.
ability Log where
  log: Text → {Log} ()

def announced (work: () → {e} Nat): {Log | e} Nat :=
  Log.log "starting"
  work ()

def both(): {Log} Nat := announced (() =>
  Log.log "working"
  1)
