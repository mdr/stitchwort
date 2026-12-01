# E-INCLUDE-NOT-TEXT: An included file that isn't UTF-8 text

`include` turns a file's bytes into a `Text` literal, so the file has to be valid UTF-8. A binary file, such as an image or an archive, has no text to include, and the error names it.
