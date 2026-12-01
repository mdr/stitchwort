# E-MALFORMED: Malformed core term

The kernel refused a core term it should never be given: an empty group of definitions, a reference to an unknown definition, a body that doesn't start with its parameters, a constructor with the wrong number of result indices, or a record with the wrong shape. The elaborator never produces one, so this is a bug in the compiler (or a malformed library file), not a mistake in your program.
