-- expect-error: E-UNKNOWN-NAME
-- `.eq` after a definition's name is its equation, though its type has a
-- method `eq`, which the same words call on a parameter.
type Column = { name: Text }

def Column.eq (a b: Column): Bool := a.name = b.name

def onParameter (x y: Column): Bool := x.eq y

def grams: Column := { name = "grams" }

def onDefinition (x: Column): Bool := grams.eq x
