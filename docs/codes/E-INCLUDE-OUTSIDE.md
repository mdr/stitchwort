# E-INCLUDE-OUTSIDE: An `include` that leaves the project folder

An included file must be inside the project folder (or the file's folder, for a file checked on its own). A path that climbs out with `..`, an absolute path, a path with a backslash, or a symlink that leads out of the folder is refused here.

```sw broken
def input: Text := include "../outside.txt"
```

```sw fixed
def input: Text := include "fixed.sw"
```
