-- The lemma offered for a goal that is a computation writes its row as a
-- definition's result does, without brackets, which would make a record of
-- it.
def ask (question: Text): {IO} Nat :=
  if question == "" then ?
  else
    IO.print question
    0
