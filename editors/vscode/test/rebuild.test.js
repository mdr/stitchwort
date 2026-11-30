'use strict';
// The rebuild watcher's decisions (rebuild.js) with a fake clock and fake stat
// results. The VS Code glue that acts on them is not covered here; see
// "End-to-end check" in README.md.
const test = require('node:test');
const assert = require('node:assert');
const r = require('../rebuild');

const exe = (mtimeMs, size = 1000, ino = 1) => ({ mtimeMs, size, ino, mode: 0o755, isFile: true });

// A clock whose timers run when `advance` passes their time.
function harness(initial) {
  let now = 0;
  let timers = [];
  let nextId = 1;
  let st = initial;
  let trigger;
  const rebuilt = [];
  const w = r.createBinaryWatcher({
    stat: () => {
      if (st instanceof Error) throw st;
      return st;
    },
    watch: (t) => {
      trigger = t;
      return () => (trigger = undefined);
    },
    setTimer: (fn, ms) => {
      const id = nextId++;
      timers.push({ id, at: now + ms, fn });
      return id;
    },
    clearTimer: (id) => (timers = timers.filter((t) => t.id !== id)),
    onRebuilt: () => rebuilt.push(now),
  });
  w.start();
  return {
    w,
    rebuilt,
    set: (s) => (st = s),
    event: () => trigger && trigger(),
    advance(ms) {
      const end = now + ms;
      for (;;) {
        const due = timers.filter((t) => t.at <= end).sort((a, b) => a.at - b.at || a.id - b.id)[0];
        if (!due) break;
        timers = timers.filter((t) => t !== due);
        now = due.at;
        due.fn();
      }
      now = end;
    },
  };
}

test('fingerprint: only a non-empty executable file counts', () => {
  assert.strictEqual(r.fingerprint(null), null);
  assert.strictEqual(r.fingerprint({ ...exe(1), size: 0 }), null);
  assert.strictEqual(r.fingerprint({ ...exe(1), mode: 0o644 }), null);
  assert.strictEqual(r.fingerprint({ ...exe(1), isFile: false }), null);
  assert.notStrictEqual(r.fingerprint(exe(1)), r.fingerprint(exe(2)));
  assert.notStrictEqual(r.fingerprint(exe(1, 10, 1)), r.fingerprint(exe(1, 10, 2)), 'a replaced file');
});

test('an untouched binary never restarts the server', () => {
  const h = harness(exe(1));
  h.advance(60_000);
  assert.deepStrictEqual(h.rebuilt, []);
});

test('a rebuild restarts once, after the quiet period', () => {
  const h = harness(exe(1));
  h.set(exe(2));
  h.event();
  h.advance(400);
  assert.deepStrictEqual(h.rebuilt, [], 'not before the file has been quiet');
  h.advance(200);
  assert.strictEqual(h.rebuilt.length, 1);
  h.advance(60_000);
  assert.strictEqual(h.rebuilt.length, 1, 'once only');
});

test('a binary written in steps restarts once, after the last step', () => {
  const h = harness(exe(1, 1000));
  for (let i = 1; i <= 5; i++) {
    h.set(exe(1 + i, 1000 * i + 1000));
    h.event();
    h.advance(300); // less than the quiet period
  }
  assert.deepStrictEqual(h.rebuilt, []);
  h.advance(1000);
  assert.strictEqual(h.rebuilt.length, 1);
});

test('a change that lands during the quiet period (no event) extends it', () => {
  const h = harness(exe(1));
  h.set(exe(2));
  h.event();
  h.advance(300);
  h.set(exe(3, 2000)); // the event for this write never came
  h.advance(300); // the quiet period ends; the stat differs from the start of it
  assert.deepStrictEqual(h.rebuilt, []);
  h.advance(1000);
  assert.strictEqual(h.rebuilt.length, 1);
});

test('a binary that vanishes mid-build waits, then restarts when it is back', () => {
  const h = harness(exe(1));
  h.set(null);
  h.event();
  h.advance(10_000);
  assert.deepStrictEqual(h.rebuilt, [], 'no restart onto nothing');
  assert.ok(h.w.isWaiting());
  h.set(Object.assign(new Error('ENOENT'), { code: 'ENOENT' }));
  h.advance(5000);
  assert.deepStrictEqual(h.rebuilt, []);
  h.set({ ...exe(5), size: 0 }); // created, not yet written
  h.advance(5000);
  assert.deepStrictEqual(h.rebuilt, []);
  h.set(exe(5, 4000, 7)); // linked
  h.advance(5000); // no fs event arrives: the poll finds it
  assert.strictEqual(h.rebuilt.length, 1);
  assert.ok(!h.w.isWaiting());
});

test('a rebuild that gives the same binary back does not restart', () => {
  const h = harness(exe(1));
  h.set(null);
  h.event();
  h.advance(3000);
  h.set(exe(1));
  h.advance(5000);
  assert.deepStrictEqual(h.rebuilt, []);
});

test('the poll catches a replacement fs.watch missed', () => {
  const h = harness(exe(1, 1000, 1));
  h.set(exe(1, 1000, 2)); // same mtime and size, new inode
  h.advance(5000);
  assert.strictEqual(h.rebuilt.length, 1);
});

test('a binary missing at start restarts when it first appears', () => {
  const h = harness(null);
  h.set(exe(3));
  h.advance(5000);
  assert.strictEqual(h.rebuilt.length, 1);
});

test('rebase: a build the server was started from does not restart it again', () => {
  const h = harness(exe(1));
  h.set(exe(2));
  h.w.rebase();
  h.event();
  h.advance(5000);
  assert.deepStrictEqual(h.rebuilt, []);
});

test('dispose stops everything', () => {
  const h = harness(exe(1));
  h.set(exe(2));
  h.event();
  h.w.dispose();
  h.advance(10_000);
  assert.deepStrictEqual(h.rebuilt, []);
});

test('resolveExecutable: PATH lookup, then symlinks', () => {
  const exists = new Set(['/b/stitchwort', '/rel/target/release/stitchwort']);
  const deps = {
    isExecutable: (p) => exists.has(p),
    realpath: (p) => (p === '/b/stitchwort' ? '/rel/target/release/stitchwort' : p),
  };
  assert.strictEqual(r.resolveExecutable('stitchwort', '/a:/b', deps), '/rel/target/release/stitchwort');
  assert.strictEqual(r.resolveExecutable('/rel/target/release/stitchwort', '', deps), '/rel/target/release/stitchwort');
  assert.strictEqual(r.resolveExecutable('stitchwort', '/a', deps), null);
  assert.strictEqual(r.resolveExecutable('stitchwort', undefined, deps), null);
});

test('compareVersions', () => {
  assert.strictEqual(r.compareVersions('0.1.0', '0.1.0'), 0);
  assert.strictEqual(r.compareVersions('0.1.10', '0.1.9'), 1);
  assert.strictEqual(r.compareVersions('0.2', '0.10'), -1);
});

test('newerExtension: a higher version, or the same folder reinstalled', () => {
  const running = { version: '0.1.0', dir: 'local.stitchwort-0.1.0', installedAt: 100 };
  const at = (n) => ({ dirs: ['local.stitchwort-0.1.0', 'ms-python.python-1.0.0'], installedAt: () => n });
  assert.strictEqual(r.newerExtension(running, at(100)), null);
  assert.match(r.newerExtension(running, at(200)), /reinstalled/);
  assert.match(
    r.newerExtension(running, { dirs: ['local.stitchwort-0.1.0', 'local.stitchwort-0.2.0'], installedAt: () => 100 }),
    /0\.2\.0 is installed/,
  );
  assert.strictEqual(
    r.newerExtension(running, { dirs: ['local.stitchwort-0.0.9', 'local.stitchwort-0.1.0-darwin-arm64'], installedAt: () => 100 }),
    null,
  );
  assert.strictEqual(r.newerExtension(running, { dirs: [], installedAt: () => null }), null, 'the running folder removed: nothing to say');
});

test('restarter: stop then start, one at a time, joined while waiting, survives a failed stop', async () => {
  const log = [];
  let release;
  const gate = new Promise((res) => (release = res));
  let failStop = false;
  const restart = r.createRestarter({
    stop: async () => {
      log.push('stop');
      await gate;
      if (failStop) throw new Error('already dead');
    },
    start: () => log.push('start'),
  });
  const a = restart();
  await Promise.resolve();
  await Promise.resolve();
  const b = restart(); // arrives while the first is stopping: queued behind it
  const c = restart(); // joins b
  assert.strictEqual(b, c);
  release();
  await Promise.all([a, b]);
  assert.deepStrictEqual(log, ['stop', 'start', 'stop', 'start']);
  failStop = true;
  await restart();
  assert.deepStrictEqual(log.slice(4), ['stop', 'start']);
});

test('package.json declares the setting, on by default; the extension reads it', () => {
  const pkg = require('../package.json');
  const s = pkg.contributes.configuration.properties['stitchwort.restartOnRebuild'];
  assert.strictEqual(s.type, 'boolean');
  assert.strictEqual(s.default, true);
  assert.match(require('node:fs').readFileSync(require.resolve('../extension.js'), 'utf8'), /get\('restartOnRebuild'\)/);
});
