// `web/serve.sh --no-build`: what it sends, that it answers many requests at
// once, and what it says where the port is taken.
//
//   node --test web/tests/serve.test.mjs

import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { staticServer } from "../static-server.mjs";

const serve = join(dirname(fileURLToPath(import.meta.url)), "..", "serve.sh");

/** Starts serve.sh on `port`; `done` gives its exit status and all it printed to standard error. */
function start(port) {
  const child = spawn(serve, ["--no-build"], { env: { ...process.env, PORT: String(port) }, stdio: ["ignore", "pipe", "pipe"] });
  let errors = "";
  child.stderr.on("data", (d) => { errors += d; });
  const done = new Promise((ok) => child.on("close", (status) => ok({ status, errors })));
  const address = new Promise((ok, fail) => {
    let out = "";
    child.stdout.on("data", (d) => {
      out += d;
      const m = /Playground: +(http:\S+)\/index\.html/.exec(out);
      if (m) ok(m[1]);
    });
    done.then(() => fail(new Error(`serve.sh ended: ${errors}`)));
  });
  return { child, address, done };
}

test("sends pages, folders and types, uncached, to many at once", async () => {
  const server = start(0);
  try {
    const base = await server.address;
    const page = await fetch(base + "/index.html");
    assert.equal(page.status, 200);
    assert.equal(page.headers.get("cache-control"), "no-store");
    assert.match(page.headers.get("content-type"), /^text\/html/);
    const length = (await page.arrayBuffer()).byteLength;

    const root = await fetch(base + "/");
    assert.equal((await root.arrayBuffer()).byteLength, length);
    const folder = await fetch(base + "/tests", { redirect: "manual" });
    assert.equal(folder.status, 301);
    assert.equal(folder.headers.get("location"), "/tests/");
    for (const missing of ["/nothing", "/index.html/", "/..%2fCLAUDE.md"]) {
      assert.equal((await fetch(base + missing)).status, 404, missing);
    }
    assert.equal((await fetch(base + "/%")).status, 400);

    const many = await Promise.all(Array.from({ length: 200 }, async () => {
      const answer = await fetch(base + "/index.html", { headers: { connection: "close" } });
      return (await answer.arrayBuffer()).byteLength;
    }));
    assert.deepEqual(many, Array(200).fill(length));
  } finally {
    server.child.kill();
    await server.done;
  }
});

test("suggests a free port where its own is taken", async () => {
  const holder = createServer();
  await new Promise((ok) => holder.listen(0, "127.0.0.1", ok));
  const taken = holder.address().port;
  const server = start(taken);
  server.address.catch(() => {});
  try {
    const { status, errors } = await server.done;
    assert.equal(status, 1);
    const suggested = /(\d+) is free: PORT=\1 /.exec(errors);
    assert.ok(suggested, errors);
    assert.notEqual(Number(suggested[1]), taken);
  } finally {
    server.child.kill();
    holder.close();
  }
});

// What the browser tests ask of the server (tests/browser.mjs).
test("sends replaced files, further headers and compressed files", async () => {
  const dir = mkdtempSync(join(tmpdir(), "stitchwort-serve-"));
  writeFileSync(join(dir, "a.wasm"), "module");
  const server = staticServer(dir, {
    override: (path) => (path === "/b.js" ? "replaced" : undefined),
    headers: () => ({ "cross-origin-opener-policy": "same-origin" }),
    gzipped: (file) => file.endsWith(".wasm"),
  });
  await new Promise((ok) => server.listen(0, "127.0.0.1", ok));
  try {
    const base = `http://127.0.0.1:${server.address().port}`;
    const replaced = await fetch(base + "/b.js");
    assert.equal(await replaced.text(), "replaced");
    assert.equal(replaced.headers.get("content-type"), "text/javascript");
    assert.equal(replaced.headers.get("cross-origin-opener-policy"), "same-origin");
    const packed = await fetch(base + "/a.wasm");
    assert.equal(packed.headers.get("content-encoding"), "gzip");
    assert.equal(packed.headers.get("content-type"), "application/wasm");
    assert.equal(await packed.text(), "module");
  } finally {
    server.close();
    server.closeAllConnections();
    rmSync(dir, { recursive: true });
  }
});
