# E-INPUT: A playground program read past the end of its input

The playground gives a program a fixed input, and `IO.readLine()` returns `None` once it is used up. A program that keeps reading past the end more times than the playground allows is stopped with this error rather than left to spin until the page's timeout; a program should stop at `None` or handle it.
