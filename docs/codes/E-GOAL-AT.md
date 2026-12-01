# E-GOAL-AT: `goal --at` was given a place it can't use

`goal --at FILE:LINE[:COL]` asks what is in scope at a place in a file, and a place it can't use is refused before anything is checked: a malformed argument, line or column 0, a file it can't read, a line past the end, or a project it can't load. Check the path and the numbers, which count from 1.
