# The Stitchwort guide

Stitchwort is a functional language with dependent types. Its programs are total: every function finishes unless its type says otherwise. You can state facts about your programs as theorems, and the compiler checks the proofs. Side effects are described in types as abilities. Programs run on a fast native runtime, and exported functions compile to JavaScript modules with TypeScript declarations.

This guide is for programmers who know a language like Scala or TypeScript. It doesn't assume you know type theory. It sits between two other documents:

- the playground's **feature tour** (the Guide tab in the playground, `web/guide/`), a page per feature with a runnable example;
- the **reference**: [syntax.md](../syntax.md) (the surface language, in detail), [core.md](../core.md) (the core language and kernel), [projects.md](../projects.md), [testing.md](../testing.md), and the design notes in [proposals/](../proposals/).

The guide explains how things work and why, shows the idioms, and shows what the compiler says when something is wrong and how to read it. Where it says less than the reference, it links to it.

To learn proving about programs hands-on in VS Code first, open the tutorial [tutorial/01-proving-programs.sw](../tutorial/01-proving-programs.sw) in the editor and follow its steps (about 40 minutes).

## Chapters

1. [Getting started](01-getting-started.md): installing, the `stitchwort` command, projects, the playground and editor support.
2. [Values and definitions](02-values-and-definitions.md): definitions, doc comments, blocks, `if`, text and interpolation, numbers.
3. [Data](03-data.md): variants, records, field defaults, pattern matching, conditions on cases and exhaustiveness.
4. [Functions](04-functions.md): lambdas, type parameters, named arguments and defaults, dot notation, pipes, sections, local definitions, functions written as their cases (`match |`, `match some |`, `matches |`).
5. [Interfaces](05-interfaces.md): interfaces and instances, `auto`, and the equality, order and text every type gets.
6. [Namespaces, projects and the library](06-namespaces-and-library.md): imports, multi-file projects, abstract types, and a tour of `List`, `Option`, `Result`, `Either`, `Text`, `Map`, `Set`, `NonEmptyList` and `Vec`.
7. [Recursion and termination](07-recursion.md): structural recursion, `decreasing`, mutual recursion, recursion through containers, `Partial`.
8. [Abilities](08-abilities.md): declaring and handling effects, effect polymorphism, `Fail`, `Abort`, `Throw`, `Each`, a service without a network, routes, and `IO`.
9. [Testing](09-testing.md): tests, what a failing test tells you, testing effectful code.
10. [Proofs](10-proofs.md): `theorem`, `byComputing`, induction, `rewrite`, `calc`, `arithmetic`, goals, induction that follows a function, cases with conditions, tests and the statements they stand for (`.read`, patterns on a test fact), `opaque`, dependent types, proofs about effectful code, `audit`, and a worked example.
11. [Running and shipping](11-running-and-shipping.md): the runtimes, standalone executables, a command line (`Args`), exporting to JavaScript and TypeScript, performance.
12. [Write a service](12-write-a-service.md): an HTTP service with JSON from start to finish: its types, rules, routes, tests with no network, `main`, and a theorem about it.
13. [A service that remembers](13-a-service-that-remembers.md): state kept between requests and saved to a file, settings and a secret from the environment, a key in a header, and a restart as a test.
14. [A service with a database](14-a-service-with-a-database.md): tables, queries and writes as values, tested on a model with no database; the same program on PostgreSQL; a second migration, a type for each kind of number, a join and totals by group; two requests at once, something that runs out, signing in, and SQL text; and what to know when the service is in use.
15. [A rule about every request](15-a-rule-about-every-request.md): a rule about the tables of chapter 14's service, proved for every request and for many at once; rules kept by looking first, rules about a sum and about something that runs out; two doctors who go off call at one moment (write skew); what is trusted; and what to look for in a service that somebody else proved.
16. [Somebody else's API](16-somebody-elses-api.md): taking a payment through another company's API without charging twice or losing an order: a saved key, a worker that asks again, a signed webhook, every order of the two in a test, the last place on a course held and then paid for, and a theorem about any answers, requests and rounds of the worker, mixed in any way.

## The examples are checked

This section is for people who change the guide or the compiler, in the compiler's repository; its paths are from there.

Every piece of Stitchwort code in this guide is quoted from a file in [examples/](examples/), and every compiler message and program output is what the compiler printed for it. The test `crates/cli/tests/tools/guide.rs` checks that each example file type-checks and passes its tests (the files in `examples/errors/` must fail to check, and those in `examples/failing/` have failing tests), and that each quoted block still matches its file and the compiler's output. After changing an example or the compiler, regenerate the quoted blocks with

```sh
task guide:update    # STITCHWORT_GUIDE_UPDATE=1 cargo nextest run --release -p stitchwort-cli --test tools -E 'test(/the_guide_quotes_its_examples_and_the_compiler/)'
```

and review the diff. `task guide:refill CHAPTER=04-functions COMPILER=PATH` does the same for one chapter with a compiler that is already built: it shows the change, and makes it with `WRITE=1`. The test is in the `tools` test binary, not `--test guide`: `nix develop -c cargo nextest run --release -p stitchwort-cli --test tools -E 'test(/the_guide_quotes_its_examples_and_the_compiler/)'`. In the Markdown source, a comment before each block says where it comes from: `<!-- snippet: values.sw#blocks -->` is the part of `examples/values.sw` between `-- begin blocks` and `-- end blocks`, `<!-- snippet: FILE@name -->` is the declaration `name`, and `<!-- output: check errors/missing-case.sw -->` is what `stitchwort check errors/missing-case.sw` prints, run in `examples/`.

To check or test a standard-library file the guide quotes, run `stitchwort check --std --std-dir . <file>` or `stitchwort test --std --std-dir . <namespace>` from `crates/elab/src/std`; `stitchwort test --only <name>` runs one test.
