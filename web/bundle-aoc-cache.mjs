// Writes the AoC project's check-cache entries for the playground's language
// server, as files fetched lazily when a day is opened (SW-3061):
//   node web/bundle-aoc-cache.mjs PKG_DIR
// checks the bundled AoC project (PKG_DIR/projects/aoc) in the page's own
// WebAssembly, as the playground's worker does (the library replayed from
// std.cache.gz, the project at /playground/aoc, one document opened), and
// keeps every namespace entry the server's check cache writes. They are
// grouped, and written under PKG_DIR/projects/aoc.cache/:
//   common.cache.gz       the namespaces no day owns (Aoc.Common and the like)
//   YYYY-dayNN.cache.gz   a day's own namespaces (its program, tests, proofs)
//   index.json            the files, with their sizes and what they hold; for
//                         a day, also `library`: the library files checking
//                         its namespaces loads (paths under std/, in the
//                         order they load), which the page fetches from
//                         pkg/std.cache/ before the rest of the library
// Each file is gzipped records: u32 unit length, the unit (`ns.Aoc.Common+nav+ty`),
// the 32-byte key, u32 entry length, the entry (little-endian). The page hands them
// to the worker (`restore_cache_entry`), which puts them in the project's in-memory
// store before the day is checked. An entry is found only by a key covering its
// namespace's text, the configuration and the namespace set, and the
// compiler build and limits, so a file for other texts or another build is not
// wrong, only unused. The stack guard is one of the limits (WebKit's is
// smaller, web/stack-guard.js), so the entries for WebKit are made the same way in
// a second instance of the WebAssembly, under aoc.cache.webkit/. Run by
// web/build.sh after the projects and the library's cache are written, with a
// main-thread stack (`node --stack-size=3500`) that the deepest namespaces fit in,
// so that their entries are made too.
//
// A step-count function (`f.time`) is in the entry of whichever namespace named
// it first, which follows the order the project was checked in. A reader who
// opens another day checks in another order, makes `f.time` before the entry
// that holds it arrives, and that entry is then not used: the namespace would be
// checked in the tab on every visit (SW-5823). So the project is checked again
// from its entries with `set_time_functions_apart`, which writes such entries
// again to depend on `f.time` (and those of the namespaces that use them, if their
// keys change), until a check writes nothing; each namespace's last entry is kept.
// A namespace whose check fails has no entry, and the build says so rather than
// passing quietly: the page checks it in the tab, where the same limits may
// refuse it as the build's did.
import { readFileSync, writeFileSync, mkdirSync, rmSync } from "node:fs";
import { gunzipSync, gzipSync } from "node:zlib";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const pkg = resolve(process.argv[2] ?? "web/pkg");
const { WEBKIT_GUARD } = await import(pathToFileURL(join(pkg, "..", "stack-guard.js")).href);
const module = readFileSync(join(pkg, "stitchwort_web_bg.wasm"));
const std = new Uint8Array(readFileSync(join(pkg, "std.bundle")));
const aoc = join(pkg, "projects", "aoc");
const manifest = JSON.parse(readFileSync(join(aoc, "manifest.json"), "utf8"));
const ROOT = "/playground/aoc";
// The project's files as the page gives them to a server: the sources and the data.
const paths = [...manifest.files, ...(manifest.data ?? [])];
const texts = paths.map((p) => readFileSync(join(aoc, p), "utf8"));
// The namespaces the project's files declare, by path: what a complete cache
// has an entry for. A server's diagnostics name a file, and a namespace's
// several files (a day's Proofs/Part1.sw and Part2.sw) all declare that
// namespace, so a file is also mapped to its namespace.
const namespaceOf = new Map();
const declared = new Set();
paths.forEach((p, i) => {
  const m = /^namespace\s+([\w.]+)/m.exec(texts[i]);
  if (m) {
    namespaceOf.set(p, m[1]);
    declared.add(m[1]);
  }
});

/** The group a namespace's entry belongs to: a day's own namespaces, else `common`. */
function groupOf(unit) {
  const m = /^ns\.Aoc\.Year(\d{4})\.Day(\d{2})(?:[.+]|$)/.exec(unit);
  return m ? `${m[1]}-day${m[2]}` : "common";
}

function records(entries) {
  const parts = [];
  for (const { unit, key, entry } of entries) {
    const u = Buffer.from(unit, "utf8");
    const head = Buffer.alloc(4);
    head.writeUInt32LE(u.length);
    const tail = Buffer.alloc(4);
    tail.writeUInt32LE(entry.length);
    parts.push(head, u, Buffer.from(key), tail, Buffer.from(entry));
  }
  return Buffer.concat(parts);
}

/** A fresh instance with stack guard `guard` (null: the build's). */
async function instance(tag, guard) {
  const web = await import(`${pathToFileURL(join(pkg, "stitchwort_web.js")).href}?${tag}`);
  web.initSync({ module });
  if (guard !== null && !web.set_stack_guard(guard)) throw new Error("the guard was set too late");
  web.load_std(std);
  return web;
}

/**
 * Checks the project in a new server of `web`, from the entries `restored`; the entries it
 * wrote, and the namespaces it reported errors in, each with the first line of its error.
 * With `apart`, an entry that holds a time function of a definition outside its namespace is written again.
 */
function check(web, cacheFile, restored, apart) {
  const server = new web.LanguageServer();
  server.set_time_functions_apart(apart);
  for (const { unit, key, entry } of restored) server.restore_cache_entry(ROOT, unit, key, entry);
  if (!server.load_library_cache(new Uint8Array(gunzipSync(readFileSync(join(pkg, cacheFile)))))) {
    throw new Error(`${cacheFile} isn't this build's library cache`);
  }
  const entries = [];
  globalThis.stitchwortCacheEntry = (root, unit, key, entry) => {
    if (root === ROOT) entries.push({ unit, key: key.slice(), entry: entry.slice() });
  };
  // An error is published as a diagnostic on the file of the namespace it failed in.
  const failed = new Map();
  const at = `file://${ROOT}/`;
  const heard = (sent) => {
    for (const m of sent) {
      if (m.method !== "textDocument/publishDiagnostics" || !m.params.uri.startsWith(at)) continue;
      const name = namespaceOf.get(decodeURI(m.params.uri.slice(at.length)));
      if (name === undefined) continue;
      for (const d of m.params.diagnostics) {
        if (d.severity !== 1 || failed.has(name)) continue;
        const first = d.message.split("\n")[0];
        failed.set(name, d.code ? `${d.code}: ${first}` : first);
      }
    }
  };
  server.add_project(ROOT, ["src"], paths, texts);
  const first = manifest.days[0].open;
  const send = (m) => heard(JSON.parse(server.receive(JSON.stringify({ jsonrpc: "2.0", ...m }))));
  send({ id: 1, method: "initialize", params: { processId: null, rootUri: null, capabilities: {} } });
  send({ method: "initialized", params: {} });
  send({
    method: "textDocument/didOpen",
    params: { textDocument: { uri: `file://${ROOT}/${first}`, languageId: "stitchwort", version: 1, text: texts[paths.indexOf(first)] } },
  });
  for (let more = true; more; ) {
    const next = JSON.parse(server.tick());
    heard(next.sent);
    more = next.more;
  }
  server.free();
  return { entries, failed };
}

/** Each unit's last entry. */
function lastPerUnit(entries) {
  return [...new Map(entries.map((e) => [e.unit, e])).values()];
}

/** The entries to ship, the namespaces that failed to check, and how many the checks with time functions apart wrote again. */
function make(web, cacheFile) {
  const initial = check(web, cacheFile, [], false);
  let entries = lastPerUnit(initial.entries);
  const failed = new Map(initial.failed);
  let rewritten = 0;
  for (let pass = 0; pass < 4; pass++) {
    const again = check(web, cacheFile, entries, true);
    for (const [name, error] of again.failed) if (!failed.has(name)) failed.set(name, error);
    if (again.entries.length === 0) return { entries, failed, rewritten };
    rewritten += again.entries.length;
    entries = lastPerUnit([...entries, ...again.entries]);
  }
  throw new Error(`${cacheFile}: the entries still change after 4 checks from them`);
}

/**
 * For the library lists, in the instance `web` that made the entries, once they
 * are final: `library(namespaces, entries)` is the library files that checking
 * `namespaces` loads there, in a session that loads the library on demand and
 * replays `entries` (records), or null with a line logged if they don't check.
 * `replayed` counts the namespaces replayed and those checked again instead
 * (which only costs the build time: the files loaded are the same).
 */
function lister(web, tag, cacheFile) {
  // The library's cache for sessions outside a server.
  if (!web.load_library_cache(new Uint8Array(gunzipSync(readFileSync(join(pkg, cacheFile)))))) {
    throw new Error(`${cacheFile} isn't this build's library cache`);
  }
  const replayed = { namespaces: 0, checked: 0 };
  const library = (namespaces, entries) => {
    // The project as the server was given it, so that its entries fit.
    const r = JSON.parse(web.project_library_files(ROOT, ["src"], paths, texts, namespaces.join(","), entries));
    if (!r.ok) {
      console.log(`${tag}: no library list for ${namespaces[0]}: ${String(r.errors).split("\n")[0]}`);
      return null;
    }
    replayed.namespaces += r.replayed;
    replayed.checked += r.checked;
    return r.files;
  };
  return { library, replayed };
}

function write(dir, entries, library) {
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  const groups = new Map();
  for (const e of entries) {
    const g = groupOf(e.unit);
    if (!groups.has(g)) groups.set(g, []);
    groups.get(g).push(e);
  }
  const files = {};
  let bytes = 0;
  let lists = 0;
  // A day's namespaces use the common ones, whose entries are replayed too.
  const common = records(groups.get("common") ?? []);
  for (const [name, list] of [...groups].sort(([a], [b]) => (a < b ? -1 : 1))) {
    const own = records(list);
    const packed = gzipSync(own, { level: 9 });
    writeFileSync(join(dir, `${name}.cache.gz`), packed);
    files[name] = { bytes: packed.length, entries: list.length, namespaces: [...new Set(list.map((e) => e.unit.replace(/^ns\.|\+.*$/g, "")))].sort() };
    bytes += packed.length;
    if (name === "common") continue;
    const needs = library(files[name].namespaces, Buffer.concat([common, own]));
    if (needs !== null) {
      files[name].library = needs;
      lists += 1;
    }
  }
  writeFileSync(join(dir, "index.json"), JSON.stringify({ files }, null, 1) + "\n");
  return { count: entries.length, files: groups.size, bytes, lists };
}

for (const [dir, guard, cacheFile] of [
  ["aoc.cache", null, "std.cache.gz"],
  ["aoc.cache.webkit", WEBKIT_GUARD, "std.cache.webkit.gz"],
]) {
  const t0 = performance.now();
  const web = await instance(dir, guard);
  const { entries, failed, rewritten } = make(web, cacheFile);
  const made = ((performance.now() - t0) / 1000).toFixed(1);
  // The lists come from the entries as shipped, after the last pass.
  const { library, replayed } = lister(web, dir, cacheFile);
  const out = write(join(pkg, "projects", dir), entries, library);
  const seconds = ((performance.now() - t0) / 1000).toFixed(1);
  console.log(
    `${dir}: ${out.count} entries in ${out.files} files (${rewritten} written again to depend on time functions), ${out.bytes} bytes gzipped, in ${made} s; ` +
      `${out.lists} days' library lists (${replayed.namespaces} namespaces replayed, ${replayed.checked} checked again), ${seconds} s in all`,
  );
  // A namespace with no entry is checked in the reader's tab instead, which the
  // page's limits may refuse as the build's did: the log says which, and why, so
  // that a deploy that loses one is noticed.
  const written = new Set(entries.map((e) => e.unit.replace(/^ns\.|\+.*$/g, "")));
  const missing = [...declared].filter((n) => !written.has(n)).sort();
  const lost = missing.filter((n) => failed.has(n));
  const quiet = missing.filter((n) => !failed.has(n));
  console.log(
    `${dir}: ${written.size} of ${declared.size} namespaces written, ${lost.length} failed to check` +
      (quiet.length ? `, ${quiet.length} with no entry and no error of their own` : ""),
  );
  for (const name of lost) console.log(`${dir}: ${name} failed to check: ${failed.get(name)}`);
  for (const name of quiet) console.log(`${dir}: ${name} has no entry: its check reported no error`);
}
