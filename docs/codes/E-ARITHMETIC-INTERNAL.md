# E-ARITHMETIC-INTERNAL: Internal: `arithmetic` made a proof that doesn't check

`arithmetic` built a term that the kernel refused, which means a bug in the compiler's `arithmetic` and not in the program. The label says what didn't check: report it, with the program that produced it. If the label says that a library name isn't available, it also says which library file declares it and whether that file is loaded: include the whole label. (A library that doesn't declare the name at all is `E-STD-BROKEN`.)
