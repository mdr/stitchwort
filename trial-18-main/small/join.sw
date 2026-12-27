import Std (List, Text)
test "by a character" := ["a", "b"].join '-' == "a-b"
test "by a text" := ["a", "b"].join "; " == "a; b"
