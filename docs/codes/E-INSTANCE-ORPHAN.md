# E-INSTANCE-ORPHAN: An instance declared outside its owners' modules

An instance must be declared in the module that owns the interface or the module that owns the type, so that every importer of either can find it. In a single file, the file is the module (`Main` unless it declares a namespace). A named alternative, a `def` of the interface's type, can be declared anywhere and passed by name.

```sw broken
import Std (Nat, Show)

instance loud: Show Nat :=
  { toText = n => "loud", toSource = n => "loud" }
```

```sw fixed
import Std (Nat, Show)

def loud: Show Nat :=
  { toText = n => "loud", toSource = n => "loud" }
```
