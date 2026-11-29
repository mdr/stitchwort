#!/usr/bin/env node
// Applies repro-pass rows (SW-5099) to the board in one locked write.
// Usage: board/apply-repro.js ROWS.jsonl [--probes DIR] [--dry-run]
//
// Each row: {"id", "result": reproduced|fixed|not-reproduced|could-not-write|
// skipped-heavy|needs-env, "exact", "probe", "command", "saw", "expected",
// "note"}. A reproduced ticket moves from state:needs-repro to state:confirmed
// and gets the case as a note (the probe file's text inline when it is short
// and found under --probes); a fixed one (its own exact repro now behaves) is
// closed as resolution:done-elsewhere; every other result leaves the labels
// and adds a note of what was tried. Only backlog and next tickets are touched.
'use strict';
const fs = require('fs');
const path = require('path');
const lib = require('./lib');

const RESULTS = ['reproduced', 'fixed', 'not-reproduced', 'could-not-write', 'skipped-heavy', 'needs-env'];
const PROBE_INLINE_MAX = 1500;

function probeText(r, dir) {
  if (!dir || !r.probe) return '';
  for (const p of [path.join(dir, r.probe), path.join(dir, path.basename(r.probe))]) {
    try {
      const s = fs.statSync(p);
      if (s.isFile() && s.size <= PROBE_INLINE_MAX) return fs.readFileSync(p, 'utf8').replace(/\s+$/, '');
    } catch (_) { /* not there */ }
  }
  return '';
}

function noteFor(r, dir) {
  const date = lib.today();
  const head = `Repro pass (SW-5099, ${date}): ${r.result}${r.exact ? ' (the ticket\'s own repro)' : ''}.`;
  const parts = [head];
  if (r.command) parts.push(`Command: \`${r.command}\``);
  if (r.saw) parts.push(`Saw: ${r.saw}`);
  if (r.expected && r.result !== 'skipped-heavy' && r.result !== 'needs-env') parts.push(`Expected: ${r.expected}`);
  if (r.note) parts.push(`Note: ${r.note}`);
  const text = r.result === 'reproduced' ? probeText(r, dir) : '';
  let out = parts.join(' ');
  if (text) out += `\n\nProbe (${path.basename(r.probe)}):\n\n\`\`\`\n${text}\n\`\`\``;
  return out;
}

function main(argv) {
  const dry = argv.includes('--dry-run');
  const pi = argv.indexOf('--probes');
  const dir = pi >= 0 ? argv[pi + 1] : null;
  const file = argv.find((a, i) => !a.startsWith('--') && (pi < 0 || i !== pi + 1));
  if (!file) throw new lib.BoardError('usage: board/apply-repro.js ROWS.jsonl [--probes DIR] [--dry-run]');
  const rows = fs.readFileSync(file, 'utf8').split('\n').filter((l) => l.trim()).map((l, i) => {
    try { return JSON.parse(l); } catch (e) { throw new lib.BoardError(`line ${i + 1}: ${e.message}`); }
  });
  for (const r of rows) {
    if (!Number.isInteger(r.id)) throw new lib.BoardError(`row without an integer id: ${JSON.stringify(r)}`);
    if (!RESULTS.includes(r.result)) throw new lib.BoardError(`SW-${r.id}: unknown result ${r.result}`);
    if (r.result === 'fixed' && !r.exact) throw new lib.BoardError(`SW-${r.id}: fixed needs the ticket's own repro (exact: true)`);
  }
  const counts = Object.fromEntries(RESULTS.map((k) => [k, 0]));
  const skipped = [];
  const apply = (d) => {
    for (const r of rows) {
      const t = d.tickets.find((x) => x.id === r.id);
      if (!t || !['backlog', 'next'].includes(t.status)) { skipped.push(`SW-${r.id} (${t ? t.status : 'not on the board'})`); continue; }
      counts[r.result] += 1;
      if (r.result === 'reproduced') {
        lib.editTicket(d, r.id, { labels: [...t.labels.filter((l) => !l.startsWith('state:')), 'state:confirmed'] });
      } else if (r.result === 'fixed') {
        lib.editTicket(d, r.id, { status: 'done', labels: [...t.labels.filter((l) => !l.startsWith('state:')), 'resolution:done-elsewhere'] });
      }
      lib.noteTicket(d, r.id, noteFor(r, dir));
    }
  };
  if (dry) apply(lib.load(lib.defaultFile())); else lib.update(apply);
  const summary = RESULTS.map((k) => `${counts[k]} ${k}`).join(', ');
  console.log(`${dry ? '(dry run) ' : ''}${summary}; ${skipped.length} skipped${skipped.length ? ': ' + skipped.join(', ') : ''}`);
  return 0;
}

try { process.exitCode = main(process.argv.slice(2)); } catch (e) {
  if (!(e instanceof lib.BoardError)) throw e;
  console.error(`apply-repro: ${e.message}`);
  process.exitCode = 1;
}
