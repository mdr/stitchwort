-- Texts that differ in a character nobody can see: does the failure show it?
test "carriage return" := "a\r" == "a"
test "zero width space" := "a\u{200B}" == "a"
test "byte order mark" := "\u{FEFF}a" == "a"
test "no-break space" := "a\u{A0}b" == "a b"
test "vertical tab" := "a\u{B}" == "a"
test "composed or not" := "\u{E9}" == "e\u{301}"
