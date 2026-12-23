# E-JS-HOST: A program that calls a host operation Node has no code for can't run under `--js`

`stitchwort run --js` runs a JavaScript program under Node.js, which can't read or write files, or listen on sockets, yet. A program that reaches a definition calling one of those host operations (`Files.onDisk`, `Net.real`, or `IO.host` with such a name) is refused before anything runs; the label names the definition and the operation. Run it without `--js`, where `stitchwort run` and built executables perform them, or run the program on a pretend disk with `Files.simulate`.
