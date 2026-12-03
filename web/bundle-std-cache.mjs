// Writes the standard library's check cache for the playground's language
// server (docs/proposals/playground-editor.md §5.2.4):
//   node web/bundle-std-cache.mjs PKG_DIR
// checks the library with PKG_DIR's WebAssembly and std.bundle, as the
// server's projects load it in the worker (`build_library_cache`), and
// writes PKG_DIR/std.cache.gz. The page's workers load it, so a project's
// library files are replayed rather than checked on every visit. It is
// compressed here rather than left to the host: GitHub Pages compresses only
// the file types it knows, and has no `.cache`. The workers decompress it
// with DecompressionStream. The cache
// is only read by the WebAssembly that made it: its keys cover the
// compiler build, the limits and the library's text. The stack guard is one
// of the limits, and WebKit runs with a smaller one than the build's
// (web/stack-guard.js), so a second cache, std.cache.webkit.gz, is made for
// it, each in a fresh instance of the WebAssembly. Run by web/build.sh
// after the WebAssembly and std.bundle are written.
//
// Each cache is also written split, so that a page can fetch the library
// files a program needs before the rest (docs/reviews/
// SW-5693-std-cache-split-sizing.md §6): PKG_DIR/std.cache/ (and
// std.cache.webkit/) holds
//   index.json    {"format": 1, "compiler", "id", "leftOut": [paths], "bytes",
//                 "entries": [{"path", "unit", "key", "size", "file", "bytes"}]}
//   NAME.gz       one library file's entry (List.Sort.gz for List/Sort.sw)
// An entry's `path` is its library file under std/, which is what a list of
// the files a program needs names (the `library` of a day in
// projects/aoc.cache/index.json); `unit` and `key` (hex) are what the entry is
// found by, `size` is its length, `file` its file here and `bytes` that file's
// length. The index's own `bytes` is the files' total. Each file is one gzipped
// record, as in the AoC cache's files: u32 unit length, the unit, the 32-byte
// key, u32 entry length, the entry (little-endian). Records can be joined, so
// files can be grouped later without a new format. The index's entries are in
// the order of their names, not the order to load them in: the server works
// that out from the library's text. The index is the WebAssembly's
// (`LibraryBundle::index`), which reads it back ignoring `file` and `bytes`.
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { gzipSync } from "node:zlib";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const pkg = resolve(process.argv[2] ?? "web/pkg");
// The page's helper, beside pkg/ (the Nix build copies it there too).
const { WEBKIT_GUARD } = await import(pathToFileURL(join(pkg, "..", "stack-guard.js")).href);
const module = readFileSync(join(pkg, "stitchwort_web_bg.wasm"));
const std = new Uint8Array(readFileSync(join(pkg, "std.bundle")));

// The cache for the guard `guard` (null: the build's), in an instance of its own:
// a guard can only be set before the first session.
async function make(file, guard) {
  const web = await import(`${pathToFileURL(join(pkg, "stitchwort_web.js")).href}?${file}`);
  web.initSync({ module });
  if (guard !== null && !web.set_stack_guard(guard)) throw new Error("the guard was set too late");
  web.load_std(std);
  const t0 = performance.now();
  const bytes = web.build_library_cache();
  const packed = gzipSync(bytes, { level: 9 });
  writeFileSync(join(pkg, file), packed);
  const seconds = ((performance.now() - t0) / 1000).toFixed(1);
  console.log(`${file}: ${packed.length} bytes (${bytes.length} unpacked) in ${seconds} s; ${web.describe_library_cache(bytes)}`);
  const dir = file.replace(/\.gz$/, "");
  const out = split(web, join(pkg, dir), bytes);
  console.log(`${dir}/: ${out.files} files, ${out.bytes} bytes, and an index of ${out.index} bytes`);
}

// Writes the cache `bytes` split into `dir`, and checks that the files put
// together again are the same cache.
function split(web, dir, bytes) {
  const parts = new web.SplitLibraryCache(bytes);
  const index = JSON.parse(parts.index());
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  const records = [];
  const names = new Set();
  index.bytes = 0;
  index.entries.forEach((entry, i) => {
    const record = parts.record(i);
    const packed = gzipSync(record, { level: 9 });
    entry.file = `${entry.path.replace(/\.sw$/, "").replaceAll("/", ".")}.gz`;
    if (names.has(entry.file)) throw new Error(`two entries for ${entry.file}`);
    names.add(entry.file);
    entry.bytes = packed.length;
    index.bytes += packed.length;
    writeFileSync(join(dir, entry.file), packed);
    records.push(record);
  });
  parts.free();
  const text = JSON.stringify(index, null, 1) + "\n";
  const joined = web.join_library_cache(text, Buffer.concat(records));
  if (!joined || Buffer.compare(joined, bytes) !== 0) {
    throw new Error(`${dir}: the split cache doesn't join into the cache it was made from`);
  }
  writeFileSync(join(dir, "index.json"), text);
  return { files: records.length, bytes: index.bytes, index: text.length };
}

await make("std.cache.gz", null);
await make("std.cache.webkit.gz", WEBKIT_GUARD);
