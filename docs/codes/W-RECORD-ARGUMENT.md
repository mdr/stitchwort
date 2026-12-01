# W-RECORD-ARGUMENT: A record argument that names the constructor's own field

A warning: `C { f = … }` on a one-field constructor declared with braces, whose field holds a record that has a field `f` too, names `C`'s own field; `C ({ … })` matches the record's.
