'use strict';
// Notices when the program the extension launches as the server is rebuilt, or
// when the installed extension is newer than the running one. No `vscode`
// import: the clock, the file system and the watcher are passed in, so
// test/rebuild.test.js drives it with a fake clock and fake stat results.
//
// A build (`cargo build --release`) writes the binary in steps, may delete and
// recreate it, and may relink it for a moment with nothing there. So a change
// is acted on only once the file has been quiet for `quietMs`, stats the same
// at the start and the end of that quiet, and is a non-empty executable file.
// While the binary is missing or incomplete the watcher waits; the old server
// keeps running meanwhile.

const fs = require('node:fs');
const path = require('node:path');

const QUIET_MS = 500;
const POLL_MS = 2000;

/**
 * What identifies a build of the binary: null when there is nothing usable
 * there (missing, not a file, empty, or not executable), else a string that
 * changes when the file is replaced or rewritten.
 * @param {{mtimeMs:number,size:number,ino:number,mode:number,isFile?:boolean}|null|undefined} st
 */
function fingerprint(st) {
  if (!st) return null;
  if (st.isFile === false) return null;
  if (!(st.size > 0)) return null;
  if (!(st.mode & 0o111)) return null;
  return `${st.mtimeMs}:${st.size}:${st.ino}`;
}

/**
 * Watches one file for a finished rebuild.
 * @param {object} o
 * @param {() => object|null} o.stat    current stat of the (resolved) binary, null when missing
 * @param {(trigger: () => void) => (() => void)} o.watch  call `trigger` on any file-system event near the binary; returns a disposer
 * @param {(fn: () => void, ms: number) => any} o.setTimer
 * @param {(handle: any) => void} o.clearTimer
 * @param {() => void} o.onRebuilt      the binary is complete and differs from the last one seen
 * @param {number} [o.quietMs]
 * @param {number} [o.pollMs]           a stat this often catches what fs.watch missed (replaced files, symlink retargets)
 */
function createBinaryWatcher(o) {
  const quietMs = o.quietMs ?? QUIET_MS;
  const pollMs = o.pollMs ?? POLL_MS;
  const safeStat = () => {
    try {
      return o.stat();
    } catch {
      return null;
    }
  };
  let baseline = null; // fingerprint of the build the running server was started from
  let atTouch = null; // fingerprint when the quiet period began
  let polled = null;
  let waiting = false; // missing or incomplete at the last settle
  let debounce;
  let pollTimer;
  let unwatch;
  let disposed = false;

  function touch() {
    if (disposed) return;
    atTouch = fingerprint(safeStat());
    if (debounce !== undefined) o.clearTimer(debounce);
    debounce = o.setTimer(settle, quietMs);
  }

  function settle() {
    debounce = undefined;
    if (disposed) return;
    const now = fingerprint(safeStat());
    if (now === null) {
      waiting = true; // mid-build: leave the running server alone
      return;
    }
    if (now !== atTouch) return touch(); // still being written
    waiting = false;
    if (now !== baseline) {
      baseline = now;
      o.onRebuilt();
    }
  }

  function poll() {
    pollTimer = undefined;
    if (disposed) return;
    const f = fingerprint(safeStat());
    if (f !== polled || (waiting && debounce === undefined)) {
      polled = f;
      if (f !== baseline || waiting) touch();
    }
    pollTimer = o.setTimer(poll, pollMs);
  }

  return {
    start() {
      baseline = fingerprint(safeStat());
      polled = baseline;
      unwatch = o.watch(touch);
      pollTimer = o.setTimer(poll, pollMs);
    },
    /** The server was restarted by hand or by a setting change: judge later builds against this one. */
    rebase() {
      baseline = fingerprint(safeStat());
    },
    isWaiting: () => waiting,
    dispose() {
      disposed = true;
      if (debounce !== undefined) o.clearTimer(debounce);
      if (pollTimer !== undefined) o.clearTimer(pollTimer);
      if (unwatch) unwatch();
    },
  };
}

/**
 * The file the server command runs: a bare name is looked up on PATH as the OS
 * would, then symlinks are followed. Null when it can't be found.
 * @param {string} command
 * @param {string|undefined} pathEnv
 * @param {{realpath?:(p:string)=>string, isExecutable?:(p:string)=>boolean, sep?:string}} [deps]
 */
function resolveExecutable(command, pathEnv, deps = {}) {
  const realpath = deps.realpath || fs.realpathSync;
  const isExecutable =
    deps.isExecutable ||
    ((p) => {
      try {
        fs.accessSync(p, fs.constants.X_OK);
        return fs.statSync(p).isFile();
      } catch {
        return false;
      }
    });
  const candidates = command.includes('/')
    ? [command]
    : (pathEnv || '').split(path.delimiter).filter(Boolean).map((d) => path.join(d, command));
  for (const c of candidates) {
    if (!isExecutable(c)) continue;
    try {
      return realpath(c);
    } catch {
      return c;
    }
  }
  return null;
}

/** -1, 0 or 1 comparing dotted numeric versions ("0.1.0" < "0.1.10"). */
function compareVersions(a, b) {
  const pa = String(a).split(/[.-]/).map((x) => parseInt(x, 10) || 0);
  const pb = String(b).split(/[.-]/).map((x) => parseInt(x, 10) || 0);
  for (let i = 0; i < Math.max(pa.length, pb.length); i++) {
    const d = (pa[i] || 0) - (pb[i] || 0);
    if (d) return d < 0 ? -1 : 1;
  }
  return 0;
}

const EXTENSION_DIR = /^local\.stitchwort-(\d[^/]*?)(?:-[a-z0-9-]+)?$/;

/**
 * Whether the installed extension is newer than the running one.
 * @param {{version:string, dir:string, installedAt:number|null}} running the one that was activated: its folder name's version, and its package.json's mtime then
 * @param {{dirs:string[], installedAt:(dir:string)=>number|null}} installed the folders in the extensions folder, and each one's package.json mtime now
 * @returns {string|null} the reason to offer a reload, or null
 */
function newerExtension(running, installed) {
  let best = null;
  for (const dir of installed.dirs) {
    const m = EXTENSION_DIR.exec(dir);
    if (!m) continue;
    const v = m[1];
    if (dir === running.dir) {
      const at = installed.installedAt(dir);
      if (at !== null && running.installedAt !== null && at !== running.installedAt) {
        best = best || `reinstalled (${v})`;
      }
    } else if (compareVersions(v, running.version) > 0) {
      best = `version ${v} is installed; ${running.version} is running`;
    }
  }
  return best;
}

/**
 * Restarts run one at a time, and a request that arrives while one is waiting
 * to begin joins it. A stop that fails (the server had already died) doesn't
 * keep the new one from starting.
 * @param {{stop:()=>any, start:()=>void}} o
 */
function createRestarter(o) {
  let running = Promise.resolve();
  let queued = null;
  return function restart() {
    if (queued) return queued;
    queued = running.then(async () => {
      queued = null;
      try {
        await o.stop();
      } catch {
        // already gone
      }
      o.start();
    });
    running = queued.catch(() => {});
    return queued;
  };
}

module.exports = { createRestarter, QUIET_MS, POLL_MS, fingerprint, createBinaryWatcher, resolveExecutable, compareVersions, newerExtension };
