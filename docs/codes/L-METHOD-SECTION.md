# L-METHOD-SECTION: A lambda that only calls methods on its parameter

A hint: a lambda `x => x.f.g args` whose `x` is used nowhere else, has no written type, and whose body starts with a dot chain on it, is the method section `.f.g args`. The elaborator makes this the function itself, so the two are convertible and hashes may move through the edited declarations. `lint --fix=method-section` writes the section, bracketed where it takes arguments or an operator and is itself an argument.
