# E-IMPORT: The shared prefix of the import errors

No diagnostic has the code `E-IMPORT` on its own; the import errors are `E-IMPORT-CLASH`, `E-IMPORT-UNKNOWN` and `E-IMPORT-WILDCARD`. `E-IMPORT-CLASH` means an import brings in a name, or a namespace as a qualifier, that the file or its namespace also declares. `E-IMPORT-UNKNOWN` means an imported namespace or one of its listed names doesn't exist. `E-IMPORT-WILDCARD` means `(..)` names something that can't be imported whole, such as the file's own namespace or a type. See those entries for the fix.
