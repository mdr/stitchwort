// The static server for the playground, on this machine only: `web/serve.sh`
// (through serve.mjs) and the browser tests (tests/browser.mjs) use it.
//
// Every answer is sent with `Cache-Control: no-store`: after a rebuild, the
// browser must not mix an old script (say the worker) with a new WebAssembly
// bundle.

import { existsSync, readFileSync, readdirSync, statSync } from "node:fs";
import { createServer } from "node:http";
import { extname, join, resolve, sep } from "node:path";
import { gzipSync } from "node:zlib";

// .wasm needs its own type, so that the browser can compile the module as it downloads.
const TYPES = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".mjs": "text/javascript",
                ".wasm": "application/wasm", ".json": "application/json", ".css": "text/css",
                ".svg": "image/svg+xml", ".png": "image/png", ".gz": "application/gzip",
                ".txt": "text/plain; charset=utf-8", ".md": "text/markdown; charset=utf-8" };

const escape = (text) => text.replace(/[&<>"]/g, (c) => `&#${c.charCodeAt(0)};`);

/** The links of a folder that has no index.html. */
const listing = (folder) => readdirSync(folder, { withFileTypes: true })
  .map((e) => e.name + (e.isDirectory() ? "/" : ""))
  .sort()
  .map((name) => `<li><a href="${escape(encodeURI(name))}">${escape(name)}</a></li>`)
  .join("\n");

/**
 * A server, not yet listening, for the files under `dir`.
 * `headers()` gives further headers for each answer, `override(path)` the text
 * to send in place of the file at a URL path, and `gzipped(file)` says which
 * files to send compressed.
 */
export function staticServer(dir, { headers = () => ({}), override = () => undefined, gzipped = () => false } = {}) {
  const root = resolve(dir);

  const answer = (req, res) => {
    const send = (status, type, body, extra = {}) => {
      res.writeHead(status, { "content-type": type, "content-length": Buffer.byteLength(body), "cache-control": "no-store",
                              ...extra, ...headers() });
      res.end(body);
    };
    const notFound = () => send(404, TYPES[".txt"], "not found");

    const url = new URL("http://localhost" + req.url);
    let path;
    try {
      path = decodeURIComponent(url.pathname);
    } catch {
      return send(400, TYPES[".txt"], "bad request");
    }
    const replaced = override(path);
    if (replaced !== undefined) return send(200, TYPES[extname(path)] ?? TYPES[".txt"], replaced);

    let file = resolve(root, "." + path);
    if ((file !== root && !file.startsWith(root + sep)) || !existsSync(file)) return notFound();
    if (statSync(file).isDirectory()) {
      // Without the final slash, the page's relative links would start a folder too high.
      if (!path.endsWith("/")) return send(301, TYPES[".txt"], "", { location: url.pathname + "/" + url.search });
      const index = join(file, "index.html");
      if (!existsSync(index)) return send(200, TYPES[".html"], `<!DOCTYPE html>\n<ul>\n${listing(file)}\n</ul>\n`);
      file = index;
    } else if (path.endsWith("/")) {
      return notFound();
    }
    const type = TYPES[extname(file)] ?? "application/octet-stream";
    if (gzipped(file)) return send(200, type, gzipSync(readFileSync(file), { level: 1 }), { "content-encoding": "gzip" });
    send(200, type, readFileSync(file));
  };

  return createServer((req, res) => {
    try {
      answer(req, res);
    } catch (error) {
      // A file can go while a build rewrites it: fail that request, not the server.
      console.error(`${req.url}: ${error.message}`);
      if (res.headersSent) res.destroy();
      else res.writeHead(500, { "cache-control": "no-store" }).end("error");
    }
  });
}
