# E-JS-FILES: A program that uses `Files.onDisk` can't run under `--js`

`stitchwort run --js` runs a JavaScript program under Node.js, which can't read or write files yet, so a program that reaches `Files.onDisk` can't be run that way. Run it without `--js`, where `stitchwort run` and built executables read and write files, or run the program on a pretend disk with `Files.simulate`.
