# E-MUTUAL-CONSTRUCTOR: A field uses a constructor of its own group

A field's type uses a constructor of a data type defined in the same group, which would make the definition circular.

A constructor with the name of a library type does this by accident: in `type Shape = | Text (text: Text)` the second `Text` is the constructor. Write the type in full, `Std.Text`.
