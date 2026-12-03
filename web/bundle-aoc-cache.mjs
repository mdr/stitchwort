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

/**
 * Checks the project in a fresh instance with stack guard `guard` (null: the
 * build's): the entries it wrote, and `library(namespaces, entries)`, the
 * library files that checking `namespaces` loads in that instance, replaying
 * `entries` (records), or null with a line logged if they don't check there.
 */
async function check(tag, guard, cacheFile) {
  const web = await import(`${pathToFileURL(join(pkg, "stitchwort_web.js")).href}?${tag}`);
  web.initSync({ module });
  if (guard !== null && !web.set_stack_guard(guard)) throw new Error("the guard was set too late");
  web.load_std(std);
  const server = new web.LanguageServer();
  const cache = new Uint8Array(gunzipSync(readFileSync(join(pkg, cacheFile))));
  // The server's copy, and the one for sessions outside it (`library`).
  if (!server.load_library_cache(cache) || !web.load_library_cache(cache)) {
    throw new Error(`${cacheFile} isn't this build's library cache`);
  }
  const entries = [];
  globalThis.stitchwortCacheEntry = (root, unit, key, entry) => {
    if (root === ROOT) entries.push({ unit, key: key.slice(), entry: entry.slice() });
  };
  const paths = [...manifest.files, ...(manifest.data ?? [])];
  const texts = paths.map((p) => readFileSync(join(aoc, p), "utf8"));
  server.add_project(ROOT, ["src"], paths, texts);
  const first = manifest.days[0].open;
  const send = (m) => server.receive(JSON.stringify({ jsonrpc: "2.0", ...m }));
  send({ id: 1, method: "initialize", params: { processId: null, rootUri: null, capabilities: {} } });
  send({ method: "initialized", params: {} });
  send({
    method: "textDocument/didOpen",
    params: { textDocument: { uri: `file://${ROOT}/${first}`, languageId: "stitchwort", version: 1, text: texts[paths.indexOf(first)] } },
  });
  for (let more = true; more; ) more = JSON.parse(server.tick()).more;
  const replayed = { namespaces: 0, checked: 0 };
  const library = (namespaces, records) => {
    // The project as the server was given it, so that its entries fit.
    const r = JSON.parse(web.project_library_files(ROOT, ["src"], paths, texts, namespaces.join(","), records));
    if (!r.ok) {
      console.log(`${tag}: no library list for ${namespaces[0]}: ${String(r.errors).split("\n")[0]}`);
      return null;
    }
    replayed.namespaces += r.replayed;
    replayed.checked += r.checked;
    return r.files;
  };
  return { entries, library, replayed };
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
  const { entries, library, replayed } = await check(dir, guard, cacheFile);
  const out = write(join(pkg, "projects", dir), entries, library);
  const seconds = ((performance.now() - t0) / 1000).toFixed(1);
  console.log(
    `${dir}: ${out.count} entries in ${out.files} files, ${out.bytes} bytes gzipped, ` +
      `${out.lists} days' library lists (${replayed.namespaces} namespaces replayed, ${replayed.checked} checked again), in ${seconds} s`,
  );
}
