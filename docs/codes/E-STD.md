# E-STD: A standard-library fix that didn't work out

`stitchwort lint --std --fix` tries each fix on a copy of the library, loads the copy in a child process and compares every declaration's hash, and this is the code it reports when the attempt is refused: the edited library no longer loads (the message names the file and line), or a declaration was added or removed where the fix promised not to change what exists. The fix is not kept, and the output says what the attempt ran into.
