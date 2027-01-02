# A small C program.
app: main.o util.o
    cc -o app main.o util.o
main.o: main.c util.h
    cc -c main.c
util.o: util.c util.h
    cc -c util.c
docs: naïve.md 図.svg
    pandoc -o docs naïve.md
図.svg: 図.dot
    dot -Tsvg 図.dot
