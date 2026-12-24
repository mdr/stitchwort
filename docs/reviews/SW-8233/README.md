# SW-8233: four mistakes that made a service's proof check for minutes

The project is `docs/reviews/database-newcomer-trial` (a race with eight
routes). As it is, it checks. Each of these edits, made on its own in a copy,
is one of the mistakes:

| Mistake | Edit |
|---|---|
| a missing route proof | in `src/Race/Proofs.sw`, take out one of the two lines `Http.Route.fixedKeeps _ _ _ _ _ before,` at the end of `everyRequestKeepsFair` |
| a `_` that can't be filled | in the same proof, write `_` for `(Sql.Query.firstFrom (runnerById id) way event runner read)`, an argument of `recordFair` |
| a nullable column as plain text | in `src/Race/Service.sw`, `type NewClub = { name: Option Text }` for `{ name: Text }` |
| a forgotten transaction | in `src/Race/Service.sw`, `finished`: take `Sql.transaction` off the block, and put ` ()` after its closing bracket |

To measure, check the copy once with `--cache-dir` naming a folder where the
standard library's entries are and the project's aren't:

```
time stitchwort check --jobs 1 --cache-dir CACHE
```

`STITCHWORT_RETRY_METRICS=trace` says each time the whole body is elaborated
again (`settle_body`, `variables_body`), and `STITCHWORT_TRACE_MATCH=1`
prints a line for each `match` elaborated, so the lines for one `match` count
how often the proof around it was.

The small forms are the tests: `the_parts_beside_a_failed_one_are_elaborated_once`
(`crates/driver/tests/elaboration/nesting.rs`),
`examples/reject/proof-tuple-list-part-missing.sw`,
`examples/accept/failed-part-passes-another-way.sw`, and
`a_long_check_says_which_errors_it_has_found`
(`crates/cli/tests/tools/check_early.rs`).
