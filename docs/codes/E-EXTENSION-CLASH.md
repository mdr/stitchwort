# E-EXTENSION-CLASH: Adding a function that a type's namespace already has

A namespace can add functions and theorems to another namespace's type, but the type's own namespace comes first, so a function of the same name there can't also be added from elsewhere. Give the added function another name.

The same holds for a local method (`def Shape.size …` in a block): it can't take a name the type already has, its own or from an extension the file sees, since `shape.size` would then mean two things in one file.
