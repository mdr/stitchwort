# W-AFTER-SYNTAX-ERROR: Diagnostics hidden by a syntax error in another namespace

A project namespace that other namespaces use has a syntax error, so the declarations it lost are missing and the diagnostics of the namespaces using it can't be trusted. Rather than show those, the check gives this one warning, counting them and naming the broken namespace and its users. Fix the syntax error and check again to see them.
