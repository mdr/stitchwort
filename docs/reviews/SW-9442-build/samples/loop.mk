all: lib app
app: lib gen
gen: tool
    ./tool > gen
tool: app
lib: lib.c
