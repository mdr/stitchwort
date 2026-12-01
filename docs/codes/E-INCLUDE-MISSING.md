# E-INCLUDE-MISSING: An `include` of a file that isn't there

`include "path"` reads a file while checking and turns it into a `Text` literal. The path is relative to the file that includes it, and must name a file inside the project folder (or the including file's folder, for a file checked on its own). This error means the file couldn't be found; the message shows the path tried.

```sw broken
def input: Text := include "missing.txt"
```

```sw fixed
def input: Text := include "fixed.sw"
```
