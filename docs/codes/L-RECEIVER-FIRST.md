# L-RECEIVER-FIRST: A function's main value isn't its first argument

A warning: a function meant to be called with `.`, `xs.foo y`, takes its main value as its first argument; one that takes something else there reads wrong at every call. The standard library raises this to an error, since its conventions depend on it. There is no fix: whether a function is a method, and which argument is its subject, is the author's call.
