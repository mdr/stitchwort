-- expect-error: E-NOT-A-FUNCTION
-- An update of a record is written without the type's name.
type Meeting = { title: Text, minutes: Nat }

def longer (meeting: Meeting): Meeting := Meeting { meeting | minutes = 40 }

def right (meeting: Meeting): Meeting := { meeting | minutes = 40 }
