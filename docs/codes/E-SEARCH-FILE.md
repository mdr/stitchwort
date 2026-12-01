# E-SEARCH-FILE: A project search from a file that can't be searched

A search from inside a project starts at one of the project's files, and this error says the file can't be that starting point: it isn't one of the project's source files, it didn't parse, it has no namespace, or the project couldn't be checked (the message carries that error). Search from a file the project's `sources` folders include, and fix what the message names.
