# W-DECREASING-UNFOLD: A `decreasing` definition whose plain step couldn't be shown

A definition that `decreasing` accepted should also give `f.unfold` in its plain form, the step it made from the body as written. That form couldn't be generated, so the definition is proved and accepted, but `f.unfold` is stated over the generated step `f.%step` instead. This is a bug in the compiler, not in the program: report it with the program and the reason the warning carries.
