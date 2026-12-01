# E-JS-FILES: A `main` that uses `Files` can't run under `--js`

`stitchwort run --js` runs a JavaScript program under Node.js, which has no `Files` ability, so a `main` whose row includes `Files` can't be run that way. Run it without `--js`, where `stitchwort run` and built executables perform `Files`, or handle the files before `main`.
