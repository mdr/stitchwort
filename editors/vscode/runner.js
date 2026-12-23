'use strict';
// Running tests and programs through the CLI: the pieces of the run icons
// (code lenses) and the Testing panel that don't need `vscode`, so they are
// unit tested (test/runner.test.js). The CLI side is `stitchwort test --json`
// and `stitchwort run` (docs/guide/ editor section).

const cp = require('child_process');
const path = require('path');

// Commands the server's code lenses name (crates/lsp/src/lens.rs).
const RUN_TEST = 'stitchwort.runTest';
const RUN_TESTS = 'stitchwort.runTests';
const RUN_MAIN = 'stitchwort.runMain';
// Commands of the extension's own: the lens it adds beside "Run", and those
// bound to keys in package.json.
const RUN_MAIN_WITH_INPUT = 'stitchwort.runMainWithInput';
const RUN_PROJECT_TESTS = 'stitchwort.runProjectTests';
const TOGGLE_RUN_ON_SAVE = 'stitchwort.toggleRunOnSave';

// The arguments of `stitchwort test` for a `target` (a file, or a namespace of
// the project; the whole project when undefined), one test when `only` is
// given.
function testArgs({ target, only }) {
  const args = ['test'];
  if (target) args.push(target);
  if (only !== undefined) args.push('--only', only);
  args.push('--json');
  return args;
}

// Runs `stitchwort test … --json` in `cwd`. Resolves to `{ ok, tests }` from
// the program's JSON, or `{ error }` when it printed none (the file didn't
// check, no such test, no program): the error is what it wrote on standard
// error. Failing tests are not errors: the exit status is nonzero then too.
// With a `signal` (an AbortSignal), aborting kills the program and resolves to
// `{ error, cancelled: true }`.
function runTestsJson(cli, args, cwd, signal) {
  return new Promise((resolve) => {
    cp.execFile(cli, args, { cwd, maxBuffer: 64 * 1024 * 1024, signal }, (err, stdout, stderr) => {
      if (signal && signal.aborted) return resolve({ error: 'cancelled', cancelled: true, stderr });
      try {
        const parsed = JSON.parse(stdout);
        if (parsed && Array.isArray(parsed.tests)) return resolve({ ...parsed, stderr });
      } catch (e) {
        // fall through
      }
      resolve({ error: stderr.trim() || (err && err.message) || 'no result', stderr });
    });
  });
}

// One line for a test's outcome: `✓ name (cached)`, `✗ name: message`.
function summaryLine(t) {
  const mark = t.outcome === 'passed' ? '✓' : t.outcome === 'failed' ? '✗' : '!';
  const cached = t.cached ? ' (cached)' : '';
  const why = t.message ? `: ${t.message}` : '';
  return `${mark} ${t.name}${cached}${why}`;
}

const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

// "5 tests, 4 passed, 1 failed (3 cached)": the counts of a group of tests.
// Tests that are neither passed nor failed are counted as unfinished, but only when there are some.
function countsText(tests) {
  const n = (o) => tests.filter((t) => t.outcome === o).length;
  const parts = [`${n('passed')} passed`, `${n('failed')} failed`];
  const other = tests.length - n('passed') - n('failed');
  if (other) parts.push(`${other} unfinished`);
  const cached = tests.filter((t) => t.cached).length;
  return `${parts.join(', ')}${cached ? ` (${cached} cached)` : ''}`;
}

// Groups `entries` (`{ file, test }`, `file` the path to show) by file, files
// in path order and each file's tests in the order given.
function groupByFile(entries) {
  const groups = new Map();
  for (const { file, test } of entries) {
    if (!groups.has(file)) groups.set(file, []);
    groups.get(file).push(test);
  }
  return [...groups.keys()].sort().map((file) => ({ file, tests: groups.get(file) }));
}

// The output lines of a run's results: a heading per file with its counts,
// then its tests indented two spaces.
function groupedLines(entries) {
  const lines = [];
  for (const { file, tests } of groupByFile(entries)) {
    lines.push(`${file}: ${plural(tests.length, 'test', 'tests')}, ${countsText(tests)}`);
    for (const t of tests) lines.push(`  ${summaryLine(t)}`);
  }
  return lines;
}

// "1738 tests: 1738 passed, 0 failed (1700 cached), 6.3 s"; the time is left
// out when `ms` is undefined.
function totalLine(tests, ms) {
  const time = ms === undefined ? '' : `, ${(ms / 1000).toFixed(1)} s`;
  return `${plural(tests.length, 'test', 'tests')}: ${countsText(tests)}${time}`;
}

// A file item's description in the Testing panel: "5 tests" before a run,
// "4/5" once `passed` (a count) is known for every test.
function fileDescription(total, passed) {
  return passed === undefined ? plural(total, 'test', 'tests') : `${passed}/${total}`;
}

// The text of a failed test for a message: why, then the two sides, then the
// failure's notes (hints) as `note:` lines, as the terminal prints them.
function failureText(t) {
  const lines = [t.message || 'failed'];
  const c = t.failure && t.failure.comparison;
  if (c) {
    lines.push(`left:  ${c.left}`, `right: ${c.right}`);
    if (c.difference) lines.push(c.difference);
  }
  const p = t.failure && t.failure.part;
  if (p) lines.push(`in: ${p.text}`);
  const notes = (t.failure && t.failure.notes) || [];
  for (const n of notes) lines.push(`note: ${n}`);
  return lines.join('\n');
}

// "3 passed, 1 failed (2 from the cache)".
function summary(tests) {
  const n = (o) => tests.filter((t) => t.outcome === o).length;
  const parts = [`${n('passed')} passed`, `${n('failed')} failed`];
  if (n('unfinished')) parts.push(`${n('unfinished')} unfinished`);
  const cached = tests.filter((t) => t.cached).length;
  return `${parts.join(', ')}${cached ? ` (${cached} from the cache)` : ''}`;
}

// The `test "name"` declarations of a file as the server lists them
// (`stitchwort/tests`, crates/lsp/src/lens.rs), in the shape `discoverTests`
// returns plus the file's `namespace`; undefined if the answer isn't a list.
function fromServerTests(answer) {
  if (!Array.isArray(answer)) return undefined;
  return answer.map((t) => ({
    name: t.name,
    namespace: t.namespace || undefined,
    line: t.range.start.line,
    character: t.range.start.character,
    endLine: t.range.end.line,
    endCharacter: t.range.end.character,
  }));
}

// A file's tests, from the server through `ask` (a function from the request
// name to a promise of the answer), or by reading the text with
// `discoverTests` when the server doesn't answer: no server yet, an old one
// that doesn't know the request, or no answer within `timeoutMs`. `text` is
// read lazily, only for the fallback.
async function discover(ask, text, timeoutMs = 5000) {
  let timer;
  try {
    const answer = await Promise.race([
      ask(),
      new Promise((_, reject) => {
        timer = setTimeout(() => reject(new Error('timed out')), timeoutMs);
      }),
    ]);
    const found = fromServerTests(answer);
    if (found) return found;
  } catch (e) {
    // fall through
  } finally {
    clearTimeout(timer);
  }
  const read = typeof text === 'function' ? text() : text;
  const namespace = namespaceOf(read);
  return discoverTests(read).map((t) => ({ ...t, namespace }));
}

// The `test "name"` declarations of a file's text, as the Testing panel lists
// them before anything has run: `{ name, line, character }`, line from 0.
// Read with a pattern rather than a parse, so it works on every keystroke;
// tests start a line, as the formatter keeps them.
function discoverTests(text) {
  const found = [];
  const re = /^test\s+"((?:[^"\\]|\\.)*)"/;
  text.split(/\r?\n/).forEach((line, i) => {
    const m = re.exec(line);
    if (!m) return;
    let name = m[1];
    try {
      name = JSON.parse(`"${m[1]}"`);
    } catch (e) {
      // keep the raw text
    }
    found.push({ name, line: i, character: 0 });
  });
  return found;
}

// What a continuous run (run on save) reruns after `file` is saved: the whole
// project it is in as one `stitchwort test` (the test cache returns the tests
// whose code didn't change), when that project is within the request's
// `scope` (project folders; undefined means every project). Returns `{
// project, args }`, or undefined when the save is outside the scope.
function continuousJob(file, projectDirs, scope) {
  const project = projectDirs.find((d) => file.startsWith(`${d}${path.sep}`));
  if (!project || (scope && !scope.includes(project))) return undefined;
  return { project, args: testArgs({}) };
}

// The results a continuous rerun reports: those that ran now, and any failure
// (cached or not); a cached pass is already on the panel from before.
const freshResults = (tests) => tests.filter((t) => !(t.cached && t.outcome === 'passed'));

// A function that runs `fn` once, `ms` after the last call; `cancel()` drops
// a pending call. Used to gather a burst of saves into one rerun.
function debounce(fn, ms) {
  let timer;
  const call = (...args) => {
    clearTimeout(timer);
    timer = setTimeout(() => fn(...args), ms);
  };
  call.cancel = () => clearTimeout(timer);
  return call;
}

// Finds the item for a reported test by file and name, in one lookup each.
// `entries` are `{ item, file, name }`; the first of equal keys wins, and
// a test reported without a file matches by name alone.
function testIndex(entries) {
  const byKey = new Map();
  const byName = new Map();
  for (const e of entries) {
    const key = `${e.file}\0${e.name}`;
    if (!byKey.has(key)) byKey.set(key, e.item);
    if (!byName.has(e.name)) byName.set(e.name, e.item);
  }
  return (file, name) => (file ? byKey.get(`${file}\0${name}`) : byName.get(name));
}

// Runs `work(job)` for each of `jobs`, at most `limit` at a time, and calls
// `onDone(job, result)` as each finishes, so a caller reports progressively.
// Once `cancelled()` is true no further job starts. Resolves when the
// started ones are done.
async function runPool(jobs, limit, work, onDone, cancelled = () => false) {
  let next = 0;
  const worker = async () => {
    while (next < jobs.length && !cancelled()) {
      const job = jobs[next++];
      onDone(job, await work(job));
    }
  };
  await Promise.all(Array.from({ length: Math.min(limit, jobs.length) }, worker));
}

// How many `stitchwort test` runs the panel keeps going at once.
const PARALLEL_RUNS = 3;

// The folder of the nearest `stitchwort.yaml` at or above `file`, not above
// `stop`: the project a file's tests belong to, if any. `exists` tells
// whether a path is a file (injected for tests).
function projectOf(file, stop, exists) {
  let dir = path.dirname(file);
  for (;;) {
    if (exists(path.join(dir, 'stitchwort.yaml'))) return dir;
    const up = path.dirname(dir);
    if (up === dir || dir === stop || !dir.startsWith(stop)) return undefined;
    dir = up;
  }
}

// The namespace a file declares on its `namespace` line, if it has one.
function namespaceOf(text) {
  const m = /^namespace\s+([A-Za-z_][\w.']*)/m.exec(text);
  return m ? m[1] : undefined;
}

// How to test a file: in the project it belongs to (`project`, the folder of
// its `stitchwort.yaml`), by its namespace, which also runs the other files of
// that namespace (the CLI refuses a project file on its own: its imports are
// the project's); a file outside a project by its own name. `project` and
// `text` may be undefined. Returns `{ cwd, target }`, or `{ error }` for a
// project file without a `namespace` line.
function testTarget(file, project, text) {
  if (!project) return { cwd: path.dirname(file), target: path.basename(file) };
  const namespace = namespaceOf(text || '');
  if (!namespace) {
    return { error: `${path.basename(file)} is in a project but has no \`namespace\` line, so its tests can't be selected` };
  }
  return { cwd: project, target: namespace };
}

// The terminal that runs a file's `main`: `{ cwd, shellPath, shellArgs }`, or
// `{ error }`. In a project it's `run <namespace>.main` from the project
// folder (the CLI refuses a project file on its own); a file outside one runs
// by its name. `input`, a path, is the program's standard input; without it
// the program reads what is typed.
//
// VS Code closes a terminal as soon as its program exits, so a project run and
// a run with input go through `sh`, which then waits for Enter. Every value
// reaches the script as a positional parameter, never as part of its text, so
// no character in a path needs quoting.
function mainTerminal(cli, file, project, text, input) {
  const where = testTarget(file, project, text);
  if (where.error) {
    return { error: `${path.basename(file)} is in a project but has no \`namespace\` line, so its \`main\` can't be named` };
  }
  const args = ['run', project ? `${where.target}.main` : where.target];
  if (!project && input === undefined) return { cwd: where.cwd, shellPath: cli, shellArgs: args };
  const program = input === undefined ? '"$0" "$@"' : 'input=$1; shift; "$0" "$@" < "$input"';
  const script = `${program}\nprintf '\\n[exit %s: press Enter to close]' "$?"; read -r _`;
  const values = input === undefined ? args : [input, ...args];
  return { cwd: where.cwd, shellPath: '/bin/sh', shellArgs: ['-c', script, cli, ...values] };
}

// `lenses` with one more after each "Run" lens, made by `make` from it.
function withInputLens(lenses, make) {
  return lenses && lenses.flatMap((l) => (l.command && l.command.command === RUN_MAIN ? [l, make(l)] : [l]));
}

// The path of a file as `test --json` names it. In a project the names start
// with the project's folder name (`aoc/src/…`), relative to its parent; a
// file on its own is named as given, relative to where the CLI ran (`cwd`).
function reportedPath(cwd, project, file) {
  if (path.isAbsolute(file)) return file;
  if (project && file.startsWith(`${path.basename(project)}/`)) return path.join(path.dirname(project), file);
  return path.join(cwd, file);
}

module.exports = {
  namespaceOf,
  testTarget,
  reportedPath,
  RUN_TEST,
  RUN_TESTS,
  RUN_MAIN,
  RUN_MAIN_WITH_INPUT,
  mainTerminal,
  withInputLens,
  RUN_PROJECT_TESTS,
  TOGGLE_RUN_ON_SAVE,
  testArgs,
  runTestsJson,
  summaryLine,
  countsText,
  groupByFile,
  groupedLines,
  totalLine,
  fileDescription,
  failureText,
  summary,
  discoverTests,
  fromServerTests,
  continuousJob,
  freshResults,
  debounce,
  discover,
  testIndex,
  runPool,
  PARALLEL_RUNS,
  projectOf,
};
