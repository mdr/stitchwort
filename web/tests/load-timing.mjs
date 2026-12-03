// Times how the playground loads, stage by stage, as a visitor sees it:
// headless Chrome over the DevTools protocol, against a served playground
// (the deployed site by default). It measures and prints; it asserts nothing.
//
//   node web/tests/load-timing.mjs [options]
//
//   --url URL        the playground's address (default: the deployed site)
//   --hash HASH      the link to follow (default "#aoc/2026/day01")
//   --net NAME       10mbit (40 ms), 4mbit (100 ms) or none (default none)
//   --profile DIR    Chrome's profile folder, kept afterwards, so that a later
//                    run is a revisit with the same HTTP cache and service
//                    worker; without it, a fresh one, deleted at the end
//   --visits N       visits one after another, each in a new tab (default 1)
//   --gap SECONDS    wait between visits (default 2)
//   --run            press Run twice once the day is live, and time both
//   --hover-after-status  don't move the mouse onto a token until the status
//                    is up (by default from when the code shows, as a reader would)
//   --compile HOW    replace the page's WebAssembly.compile(bytes) with
//                    compileStreaming of a second fetch of the compiler:
//                    "streaming" hands it the fetch's own response, "wrapped"
//                    a response rebuilt around a byte-counting stream (as a
//                    progress bar needs). To see what V8's code cache does.
//   --no-sw          don't register the cross-origin-isolation service worker,
//                    and bypass one already registered: the page as a host
//                    that sent the headers itself would serve it (but without
//                    isolation)
//   --trace          collect V8's WebAssembly cache trace events
//   --settle SECONDS wait before closing each tab (default 3): the code cache
//                    is written some time after the compiler tiers up
//   --timeout SECONDS  give up on a visit after this (default 240)
//   --json FILE      append each visit's full record, a JSON line
//   --label TEXT     a name for the run, in the output
//   --stages         print how each stage is detected, and stop
//
// How each stage is detected is in STAGES below. Times are seconds from the
// moment the navigation is sent. Throttling is the DevTools protocol's
// Network.emulateNetworkConditions, set on every target (the page, its
// workers and the service worker, which makes the real requests once it
// controls the page) before the target runs.
//
// Chrome is found as web/tests/browser.mjs finds it. One browser at a time.

import { spawn, execFileSync } from "node:child_process";
import { appendFileSync, existsSync, mkdtempSync, rmSync } from "node:fs";
import { loadavg, tmpdir } from "node:os";
import { join, resolve } from "node:path";

const opts = { url: "https://mdr.github.io/stitchwort/", hash: "#aoc/2026/day01", net: "none", profile: null, visits: 1, gap: 2,
  run: false, "hover-after-status": false, compile: "bytes", "no-sw": false, trace: false, settle: 3, timeout: 240, json: null, label: "" };
{
  const args = process.argv.slice(2).filter((a) => a !== "--stages");
  for (let i = 0; i < args.length; i++) {
    const key = args[i].replace(/^--/, "");
    if (!(key in opts) || !args[i].startsWith("--")) throw new Error(`unknown option ${args[i]}`);
    if (typeof opts[key] === "boolean") opts[key] = true;
    else if (typeof opts[key] === "number") opts[key] = Number(args[++i]);
    else opts[key] = args[++i];
  }
}
const NETS = {
  "10mbit": { offline: false, latency: 40, downloadThroughput: 10e6 / 8, uploadThroughput: 10e6 / 8 },
  "4mbit": { offline: false, latency: 100, downloadThroughput: 4e6 / 8, uploadThroughput: 4e6 / 8 },
  none: null,
};
if (!(opts.net in NETS)) throw new Error(`--net is one of ${Object.keys(NETS).join(", ")}`);

/** The stages reported, in order: [key, heading, how it is detected]. */
const STAGES = [
  ["fcp", "page shown", "the first-contentful-paint entry of the document that stays (after the service worker's reload)"],
  ["code", "code in colour", "the editor's .cm-content has text and a span with an hl- class (polled every 25 ms)"],
  ["wasmDownloaded", "compiler downloaded", "the page calls WebAssembly.compile (it does so when the last byte is in)"],
  ["wasmCompiled", "compiler compiled", "that call's promise resolves"],
  ["libraryDownloaded", "library downloaded", "the language server's worker posts progress phase \"load\""],
  ["libraryLoaded", "library loaded", "the later of the worker's {ready} and {libraryCache} messages"],
  ["diagnostics", "first diagnostics", "the first textDocument/publishDiagnostics from the language server's worker"],
  ["semantic", "semantic colours", "the first answer to a textDocument/semanticTokens request"],
  ["hover", "hover working", "a .cm-tooltip is in the page, the mouse being moved onto a token every 0.6 s from when the code shows"],
  ["status", "proofs replayed", "the status pill reads \"… checked by the kernel\", \"… goals open\" or \"N errors\""],
];

// Chrome over the DevTools protocol ------------------------------------------

function findChrome() {
  if (process.env.CHROME) return process.env.CHROME;
  for (const app of ["/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
                     "/Applications/Chromium.app/Contents/MacOS/Chromium"]) {
    if (existsSync(app)) return app;
  }
  for (const name of ["google-chrome", "google-chrome-stable", "chromium", "chromium-browser"]) {
    try {
      return execFileSync("which", [name], { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] }).trim();
    } catch {}
  }
  throw new Error("no Chrome found: set $CHROME");
}

async function launch(chrome, profile) {
  const child = spawn(chrome, [
    "--headless=new", "--remote-debugging-port=0", `--user-data-dir=${profile}`, "--no-first-run",
    "--no-default-browser-check", "--disable-background-networking", "--disable-extensions",
    // Without these Chrome may run a tab it takes to be hidden at background priority: on a busy machine a visit's
    // compute then took 20 times as long (129 s for a first check of 6 s), in about one visit in four.
    "--disable-renderer-backgrounding", "--disable-backgrounding-occluded-windows", "--disable-background-timer-throttling",
    "--window-size=1400,900", "about:blank",
  ], { stdio: ["ignore", "ignore", "pipe"] });
  const url = await new Promise((ok, fail) => {
    let err = "";
    const timer = setTimeout(() => fail(new Error("Chrome didn't start:\n" + err)), 30000);
    child.stderr.on("data", (d) => {
      err += d;
      const m = /DevTools listening on (ws:\/\/\S+)/.exec(err);
      if (m) { clearTimeout(timer); ok(m[1]); }
    });
    child.on("exit", (code) => { clearTimeout(timer); fail(new Error(`Chrome exited (${code}):\n${err}`)); });
  });
  child.stderr.resume();
  const ws = new WebSocket(url);
  await new Promise((ok, fail) => { ws.onopen = ok; ws.onerror = () => fail(new Error("can't connect to Chrome")); });
  let next = 0;
  const waiting = new Map();
  const browser = { child, onEvent: () => {} };
  ws.onmessage = ({ data }) => {
    const msg = JSON.parse(data);
    if (msg.id !== undefined) {
      const w = waiting.get(msg.id);
      waiting.delete(msg.id);
      if (msg.error) w?.fail(new Error(`${w.method}: ${msg.error.message}`));
      else w?.ok(msg.result);
    } else {
      browser.onEvent(msg);
    }
  };
  browser.send = (method, params = {}, sessionId) => new Promise((ok, fail) => {
    const id = ++next;
    waiting.set(id, { ok, fail, method });
    ws.send(JSON.stringify({ id, method, params, sessionId }));
  });
  browser.close = async () => {
    const gone = new Promise((ok) => child.on("exit", ok));
    await browser.send("Browser.close").catch(() => child.kill());
    await gone;
  };
  return browser;
}

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

// What runs in the page ------------------------------------------------------

/**
 * Runs at the start of every document in the tab. Reports marks through
 * console.debug, with times on the machine's clock, so that they survive the
 * service worker's reload and line up with the times this script takes.
 */
function inPage(compileHow, noServiceWorker) {
  if (location.protocol === "about:") return;
  const abs = () => performance.timeOrigin + performance.now();
  const mark = (name, extra = {}) => console.debug("__load", JSON.stringify({ name, t: abs(), ...extra }));
  if (noServiceWorker) window.coi = { shouldRegister: () => false };
  mark("document", { isolated: self.crossOriginIsolated, controlled: !!navigator.serviceWorker?.controller });
  new PerformanceObserver((list) => {
    for (const e of list.getEntries()) if (e.name === "first-contentful-paint") mark("fcp", { t: performance.timeOrigin + e.startTime });
  }).observe({ type: "paint", buffered: true });

  // The compiler: when its bytes are in, and when it is compiled.
  let wasmUrl = null;
  const realFetch = self.fetch;
  self.fetch = function (input, init) {
    const url = String(input?.url ?? input);
    if (url.includes("_bg.wasm")) wasmUrl = url;
    return realFetch.call(this, input, init);
  };
  const realCompile = WebAssembly.compile.bind(WebAssembly);
  const realStreaming = WebAssembly.compileStreaming.bind(WebAssembly);
  WebAssembly.compile = async (bytes) => {
    const big = bytes.byteLength > 1e6;
    if (big) mark("wasmDownloaded", { bytes: bytes.byteLength });
    let module;
    if (big && compileHow !== "bytes" && wasmUrl) {
      const r = await realFetch(wasmUrl);
      let counted = 0;
      module = await realStreaming(compileHow === "streaming" ? r
        : new Response(r.body.pipeThrough(new TransformStream({ transform(chunk, out) { counted += chunk.length; out.enqueue(chunk); } })),
            { status: r.status, headers: r.headers }));
    } else {
      module = await realCompile(bytes);
    }
    if (big) mark("wasmCompiled", { how: compileHow });
    return module;
  };
  WebAssembly.compileStreaming = async (source) => {
    mark("wasmStreamingStarted");
    const module = await realStreaming(source);
    mark("wasmCompiled", { how: "page-streaming" });
    return module;
  };

  // The workers: which are started, what the page asks of them and when they answer.
  const once = new Set();
  const first = (name, extra) => { if (!once.has(name)) { once.add(name); mark(name, extra); } };
  let workers = 0;
  const RealWorker = self.Worker;
  self.Worker = class extends RealWorker {
    constructor(url, options) {
      super(url, options);
      const kind = String(url).split("/").pop().split("?")[0];
      const n = ++workers;
      mark("worker", { kind, n });
      const asked = new Map();
      const post = RealWorker.prototype.postMessage;
      this.postMessage = (message, ...rest) => {
        try {
          if (kind === "lsp-worker.js") {
            const rpc = typeof message === "string" ? JSON.parse(message) : message;
            if (rpc?.method && rpc.id !== undefined) { asked.set(rpc.id, rpc.method); first(`asked:${rpc.method}`); }
            else if (rpc?.method) first(`told:${rpc.method}`, { uri: rpc.params?.textDocument?.uri });
            if (message?.init) first("lspInit");
            if (message?.project) first("projectGiven", { files: message.project.paths?.length });
            if (message?.cacheEntries) mark("cacheEntriesGiven", { entries: message.cacheEntries.length });
          } else if (message?.action) {
            asked.set(message.id, { action: message.action, t: abs() });
          }
        } catch {}
        return post.call(this, message, ...rest);
      };
      this.addEventListener("message", ({ data }) => {
        try {
          if (kind === "lsp-worker.js") {
            if (data.ready !== undefined) mark("lspReady", { workerMs: data.ready });
            else if (data.libraryCache !== undefined) mark("libraryCache", { read: data.libraryCache, workerMs: data.after });
            else if (data.progress) first(`libraryPhase:${data.progress.phase}`);
            else if (data.project) mark("projectAdded", { files: data.files });
            else if (data.tick !== undefined) mark("tick", { ms: Math.round(data.tick), published: data.published });
            else if (data.phases) mark("phases", { phases: JSON.stringify(data.phases).slice(0, 1500) });
            else if (data.crashed) mark("lspCrashed", { error: String(data.crashed).slice(0, 200) });
            else if (data.searchWorker) mark("searchWorker", data.searchWorker);
            else if (data.lsp) {
              const rpc = JSON.parse(data.lsp);
              if (rpc.method === "textDocument/publishDiagnostics") {
                first("diagnostics", { uri: rpc.params.uri, count: rpc.params.diagnostics.length });
              } else if (rpc.id !== undefined && asked.has(rpc.id)) {
                first(`answered:${asked.get(rpc.id)}`, { empty: rpc.result == null });
              }
            }
          } else if (data.id !== undefined && !("output" in data) && asked.has(data.id)) {
            const { action, t } = asked.get(data.id);
            mark("workerAnswer", { kind, n, action, ms: Math.round(abs() - t), crashed: !!data.crashed });
          }
        } catch {}
      });
    }
  };

  // What is on show.
  const seen = new Set();
  setInterval(() => {
    const content = document.querySelector(".cm-content");
    if (content && content.textContent.trim() !== "" && content.querySelector('[class*="hl-"]')) first("code", { chars: content.textContent.length });
    const status = document.getElementById("status")?.textContent ?? "";
    const shape = status.replace(/\d+(\.\d+)?/g, "#");
    if (shape && !seen.has(shape)) { seen.add(shape); mark("statusText", { text: status }); }
    if (/checked by the kernel|goals? open|^\d+ errors?$/i.test(status)) first("status", { text: status });
    if (document.querySelector(".cm-tooltip")) first("hover", { text: document.querySelector(".cm-tooltip").textContent.slice(0, 80) });
    const bar = document.getElementById("load-bar");
    if (bar?.hidden) first("barHidden");
  }, 25);
}

/** Where to hover: the middle of the `n`th identifier-like coloured token on show, or null. */
const TOKEN_AT = (n) => `(() => {
  const spans = [...document.querySelectorAll('.cm-content [class*="hl-"]')].filter((s) => /^[A-Za-z][A-Za-z0-9.]{2,}$/.test(s.textContent));
  const on = spans.filter((s) => { const r = s.getBoundingClientRect(); return r.top > 0 && r.bottom < innerHeight && r.width > 0; });
  if (!on.length) return null;
  const r = on[${n} % on.length].getBoundingClientRect();
  return { x: r.left + r.width / 2, y: r.top + r.height / 2 };
})()`;

// One visit --------------------------------------------------------------------

async function visit(browser, number) {
  const marks = [];
  const requests = new Map(); // requestId → record
  const sessions = new Map(); // sessionId → { type, url }
  const notes = [];
  const wasmTrace = {};
  let pageSession = null;
  let clock = null; // wall time minus Chrome's monotonic time, from the first request

  const prepare = async (sessionId, info) => {
    sessions.set(sessionId, { type: info.type, url: info.url, sessionId });
    const send = (method, params) => browser.send(method, params, sessionId);
    const attempt = (method, params) => send(method, params).catch((e) => notes.push(`${info.type}: ${e.message}`));
    if (["page", "worker", "service_worker"].includes(info.type)) {
      // A page's and a worker's own workers wait until they are set up. The service worker is attached from the
      // browser instead, without waiting: held at its start, it never took control of the first visit (no reload,
      // no isolation). It makes no request before the reloaded page asks it to, by when its throttling is set.
      await attempt("Target.setAutoAttach", { autoAttach: true, waitForDebuggerOnStart: true, flatten: true,
        filter: [{ type: "service_worker", exclude: true }, {}] });
      await attempt("Network.enable");
      if (NETS[opts.net]) await attempt("Network.emulateNetworkConditions", NETS[opts.net]);
      if (opts["no-sw"] && info.type !== "service_worker") await attempt("Network.setBypassServiceWorker", { bypass: true });
    }
    if (info.type === "page") {
      pageSession = sessionId;
      await send("Page.enable");
      await send("Runtime.enable");
      await send("Page.addScriptToEvaluateOnNewDocument", { source: `(${inPage})(${JSON.stringify(opts.compile)}, ${opts["no-sw"]})` });
    }
    await send("Runtime.runIfWaitingForDebugger").catch(() => {});
  };

  browser.onEvent = (msg) => {
    const p = msg.params;
    switch (msg.method) {
      case "Target.attachedToTarget":
        prepare(p.sessionId, p.targetInfo);
        break;
      case "Runtime.consoleAPICalled":
        if (p.args[0]?.value === "__load") marks.push(JSON.parse(p.args[1].value));
        break;
      case "Runtime.exceptionThrown":
        notes.push(`exception: ${p.exceptionDetails.exception?.description ?? p.exceptionDetails.text}`.slice(0, 300));
        break;
      case "Network.requestWillBeSent": {
        clock ??= p.wallTime - p.timestamp;
        if (!requests.has(p.requestId)) requests.set(p.requestId, { url: p.request.url, target: sessions.get(msg.sessionId)?.type ?? "?", start: p.wallTime * 1000 });
        break;
      }
      case "Network.responseReceived": {
        const r = requests.get(p.requestId);
        if (r) Object.assign(r, { status: p.response.status, disk: !!p.response.fromDiskCache, viaWorker: !!p.response.fromServiceWorker,
          etag: p.response.headers.etag ?? p.response.headers.ETag, modified: p.response.headers["last-modified"] ?? p.response.headers["Last-Modified"],
          age: p.response.headers.age ?? p.response.headers.Age, headersAt: (clock + p.timestamp) * 1000 });
        break;
      }
      case "Network.requestWillBeSentExtraInfo": {
        const r = requests.get(p.requestId);
        const h = p.headers ?? {};
        if (r) r.conditional = h["if-none-match"] ?? h["If-None-Match"] ?? h["if-modified-since"] ?? h["If-Modified-Since"];
        break;
      }
      case "Network.responseReceivedExtraInfo": {
        const r = requests.get(p.requestId);
        if (r) r.wireStatus = p.statusCode;
        break;
      }
      case "Network.loadingFinished": {
        const r = requests.get(p.requestId);
        if (r) Object.assign(r, { end: (clock + p.timestamp) * 1000, wire: p.encodedDataLength });
        break;
      }
      case "Tracing.dataCollected":
        for (const e of p.value) if (/wasm/i.test(e.name)) wasmTrace[e.name] = (wasmTrace[e.name] ?? 0) + 1;
        break;
    }
  };

  if (opts.trace) {
    await browser.send("Tracing.start", { transferMode: "ReportEvents",
      traceConfig: { includedCategories: ["v8.wasm", "disabled-by-default-v8.wasm", "disabled-by-default-devtools.timeline", "devtools.timeline", "v8"] } });
  }
  await browser.send("Target.setAutoAttach", { autoAttach: true, waitForDebuggerOnStart: false, flatten: true });
  const { targetId } = await browser.send("Target.createTarget", { url: "about:blank" });
  for (let i = 0; !pageSession; i++) { if (i > 200) throw new Error("the tab didn't attach"); await sleep(25); }
  await sleep(200);
  const page = (method, params) => browser.send(method, params, pageSession);
  const ev = async (expression) => (await page("Runtime.evaluate", { expression, awaitPromise: true, returnByValue: true })).result?.value;
  const has = (name) => marks.find((m) => m.name === name);

  const t0 = Date.now();
  await page("Page.navigate", { url: opts.url + "index.html" + opts.hash });

  // Until the day is live: its status is up and a hover has answered (or didn't within 20 s of the status).
  let hovers = 0, lastHover = 0, timedOut = false;
  for (;;) {
    await sleep(50);
    const now = Date.now();
    if (now - t0 > opts.timeout * 1000) { timedOut = true; break; }
    if (has("status") && (has("hover") || now - has("status").t > 20000)) break;
    if (has(opts["hover-after-status"] ? "status" : "code") && !has("hover") && now - lastHover > 600) {
      lastHover = now;
      try {
        const at = await ev(TOKEN_AT(hovers++));
        if (at) {
          await page("Input.dispatchMouseEvent", { type: "mouseMoved", x: 5, y: 5 });
          await page("Input.dispatchMouseEvent", { type: "mouseMoved", x: at.x, y: at.y });
          await page("Input.dispatchMouseEvent", { type: "mouseMoved", x: at.x + 1, y: at.y });
        }
      } catch {} // the document is being replaced
    }
  }

  // A visit that never got its status: whether each worker is busy (in a long piece of work) or idle (waiting for
  // something that didn't come), by whether it answers the debugger within 3 s.
  const stuck = [];
  if (timedOut) {
    for (const { type, url, sessionId } of sessions.values()) {
      if (type !== "worker") continue;
      const answered = await Promise.race([
        browser.send("Runtime.evaluate", { expression: "1 + 1", returnByValue: true }, sessionId).then(() => true, () => null),
        sleep(3000).then(() => false),
      ]);
      if (answered !== null) stuck.push(`${url.split("/").pop().split("?")[0]} ${answered ? "idle" : "busy"}`);
    }
  }

  const runs = [];
  if (opts.run && !timedOut) {
    for (let i = 0; i < 2; i++) {
      const started = Date.now();
      await ev(`(() => { document.querySelector(".run-result")?.replaceChildren(); document.getElementById("run").click(); })()`);
      for (;;) {
        await sleep(50);
        if (await ev(`!document.getElementById("run").disabled && (document.querySelector(".run-result")?.innerText ?? "") !== ""`)) break;
        if (Date.now() - started > 120000) break;
      }
      runs.push({ ms: Date.now() - started, result: (await ev(`document.querySelector(".run-result")?.innerText ?? ""`)).slice(0, 80) });
    }
  }
  await sleep(opts.settle * 1000);
  const isolated = await ev("self.crossOriginIsolated").catch(() => null);
  const finalStatus = await ev(`document.getElementById("status")?.textContent`).catch(() => null);
  const userAgent = await ev("navigator.userAgent").catch(() => null);
  await browser.send("Target.closeTarget", { targetId });
  if (opts.trace) {
    const done = new Promise((ok) => { const old = browser.onEvent; browser.onEvent = (m) => { old(m); if (m.method === "Tracing.tracingComplete") ok(); }; });
    await browser.send("Tracing.end");
    await done;
  }
  browser.onEvent = () => {};

  // The summary.
  const at = (t) => (t === undefined ? null : (t - t0) / 1000);
  const firstOf = (name) => has(name)?.t;
  const lastOf = (name) => marks.findLast((m) => m.name === name)?.t;
  const documents = marks.filter((m) => m.name === "document");
  const stages = {
    fcp: lastOf("fcp"),
    code: lastOf("code"),
    wasmDownloaded: lastOf("wasmDownloaded"),
    wasmCompiled: lastOf("wasmCompiled"),
    libraryDownloaded: lastOf("libraryPhase:load"),
    libraryLoaded: lastOf("lspReady") === undefined || lastOf("libraryCache") === undefined ? undefined : Math.max(lastOf("lspReady"), lastOf("libraryCache")),
    diagnostics: lastOf("diagnostics"),
    semantic: marks.findLast((m) => m.name.startsWith("answered:textDocument/semanticTokens"))?.t,
    hover: firstOf("hover"),
    status: lastOf("status"),
  };
  // A request the service worker answers is seen twice: in the page (or its worker) and, as the real one, in the service worker.
  const real = [...requests.values()].filter((r) => !r.viaWorker && /^https?:/.test(r.url) && r.status !== undefined);
  const network = real.filter((r) => !r.disk);
  const short = (url) => url.replace(opts.url, "").replace(/\?.*/, "");
  const record = {
    label: opts.label, visit: number, when: new Date(t0).toISOString(), url: opts.url + opts.hash, net: opts.net, compile: opts.compile, noServiceWorker: opts["no-sw"],
    timedOut, finalStatus, isolated, userAgent, machineLoad: loadavg()[0],
    // What the language server's first check spent its time on (its own phase timers, ms).
    phases: marks.filter((m) => m.name === "phases").map((m) => { try { return JSON.parse(m.phases); } catch { return null; } }).find((p) => p?.steps > 0) ?? null,
    stages: Object.fromEntries(Object.entries(stages).map(([k, t]) => [k, at(t)])),
    documents: documents.map((d) => ({ at: at(d.t), isolated: d.isolated, controlled: d.controlled })),
    reloadCost: documents.length > 1 ? at(documents.at(-1).t) - at(documents[0].t) : 0,
    requests: { fromNetwork: network.length, fromDiskCache: real.length - network.length, revalidated: real.filter((r) => r.wireStatus === 304).length,
      wireBytes: network.reduce((n, r) => n + (r.wire ?? 0), 0) },
    big: real.filter((r) => (r.wire ?? 0) > 200e3 || /_bg\.wasm|std\.bundle|std.*cache|project\.bundle|editor\.bundle|\.cache\.gz/.test(r.url))
      .map((r) => ({ file: short(r.url), target: r.target, start: at(r.start), headers: at(r.headersAt), end: at(r.end), wire: r.wire, disk: r.disk, wireStatus: r.wireStatus, etag: r.etag, modified: r.modified, age: r.age, conditional: r.conditional })),
    workers: marks.filter((m) => m.name === "worker").map((m) => ({ kind: m.kind, at: at(m.t) })),
    workerAnswers: marks.filter((m) => m.name === "workerAnswer").map((m) => ({ worker: `${m.kind}#${m.n}`, action: m.action, at: at(m.t), ms: m.ms, crashed: m.crashed })),
    statusTexts: marks.filter((m) => m.name === "statusText").map((m) => ({ at: at(m.t), text: m.text })),
    marks: marks.filter((m) => !["statusText", "worker", "workerAnswer", "tick"].includes(m.name)).map(({ name, t, ...rest }) => ({ name, at: at(t), ...rest })),
    ticks: marks.filter((m) => m.name === "tick").map((m) => ({ at: at(m.t), ms: m.ms, published: m.published })),
    targets: [...sessions.values()].map((v) => `${v.type} ${short(v.url)}`).filter((t) => !t.includes("chrome")),
    stuck, runs, wasmTrace, notes: [...new Set(notes)],
  };
  return record;
}

function print(record) {
  const s = (t) => (t === null || t === undefined ? "    —" : t.toFixed(2).padStart(6));
  console.log(`\n== ${record.label || "visit"} #${record.visit}: ${record.url}, net ${record.net}${record.compile !== "bytes" ? `, compile ${record.compile}` : ""}${record.noServiceWorker ? ", no service worker" : ""}${record.timedOut ? " (TIMED OUT)" : ""}`);
  for (const [key, heading] of STAGES) console.log(`  ${heading.padEnd(22)} ${s(record.stages[key])} s`);
  console.log(`  documents: ${record.documents.map((d) => `${s(d.at).trim()} s${d.controlled ? " (service worker)" : ""}`).join(", ")}; reload cost ${record.reloadCost.toFixed(2)} s; isolated at the end: ${record.isolated}`);
  const r = record.requests;
  console.log(`  requests: ${r.fromNetwork} from the network (${(r.wireBytes / 1e6).toFixed(2)} MB on the wire, ${r.revalidated} answered 304), ${r.fromDiskCache} from the disk cache`);
  for (const b of record.big) console.log(`    ${b.file.padEnd(46)} ${b.target.padEnd(14)} ${s(b.start)} → ${s(b.end)} s  ${b.disk ? "disk cache" : `${((b.wire ?? 0) / 1e6).toFixed(2)} MB`}${b.wireStatus === 304 ? " (304)" : ""}`);
  console.log(`  workers: ${record.workers.map((w) => `${w.kind} at ${s(w.at).trim()}`).join(", ")}`);
  for (const a of record.workerAnswers) console.log(`    ${a.worker} ${a.action}: answered at ${s(a.at).trim()} s after ${a.ms} ms${a.crashed ? " (crashed)" : ""}`);
  console.log(`  status: ${record.statusTexts.map((t) => `${s(t.at).trim()} "${t.text}"`).join(" → ")}`);
  const longTicks = record.ticks.filter((t) => t.ms >= 100);
  console.log(`  machine load ${record.machineLoad.toFixed(0)}; language server: ${record.ticks.length} pieces of work, ${(record.ticks.reduce((n, t) => n + t.ms, 0) / 1000).toFixed(2)} s in all; over 100 ms: ${longTicks.map((t) => `${t.ms} ms ending ${s(t.at).trim()}`).join(", ") || "none"}`);
  if (record.phases) console.log(`    its first check, by phase (count, ms): ${Object.entries(record.phases.totals).map(([k, [n, ms]]) => `${k} ${n}× ${Math.round(ms)}`).join("; ")}`);
  for (const [i, run] of record.runs.entries()) console.log(`  Run ${i + 1}: ${run.ms} ms (${JSON.stringify(run.result)})`);
  if (Object.keys(record.wasmTrace).length) console.log(`  wasm trace events: ${JSON.stringify(record.wasmTrace)}`);
  if (record.stuck.length) console.log(`  timed out with: ${record.stuck.join(", ")}`);
  if (record.notes.length) console.log(`  notes: ${record.notes.join("; ")}`);
}

// Main -------------------------------------------------------------------------

if (process.argv.includes("--stages")) {
  for (const [, heading, how] of STAGES) console.log(`${heading}: ${how}`);
  process.exit(0);
}
const profile = opts.profile ? resolve(opts.profile) : mkdtempSync(join(tmpdir(), "stitchwort-load-"));
const browser = await launch(findChrome(), profile);
try {
  for (let n = 1; n <= opts.visits; n++) {
    if (n > 1) await sleep(opts.gap * 1000);
    const record = await visit(browser, n);
    print(record);
    if (opts.json) appendFileSync(opts.json, JSON.stringify(record) + "\n");
  }
} finally {
  await browser.close();
  if (!opts.profile) rmSync(profile, { recursive: true, force: true });
}
