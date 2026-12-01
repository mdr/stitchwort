# E-INCLUDE-UNAVAILABLE: `include` where there's no folder to read

`include` reads from the folder a file was loaded from. A file loaded without a folder (the playground, a test, or a source string handed to the API) has none, so there is nothing to read relative to and the include is refused.
