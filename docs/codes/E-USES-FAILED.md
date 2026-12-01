# E-USES-FAILED: A file that can't be checked until another file's error is fixed

A declaration can't be checked while something it uses has an error, and in a project that use is reported where the file imports it, or on the declaration itself, naming the file that has the error and the error's own position. Declarations that wait for it are listed, and a test that failed only because of what it uses is marked broken rather than failing on its own. Fix the error in the file the message names; nothing else can be checked before it.
