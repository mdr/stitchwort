namespace Probe

import Std (Text)

-- "é" as one code point, and as "e" with a combining accent: they print alike and aren't equal.
theorem accentsDiffer: ("\u{e9}" == "e\u{301}") = False := byComputing
