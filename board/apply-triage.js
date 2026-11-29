#!/usr/bin/env node
// Applies a grooming lane's triage rows (README, "Triage labels") to the board
// in one locked write. Usage: board/apply-triage.js ROWS.jsonl [--dry-run]
//
// Each row: {"id", "verdict": live|done-elsewhere|duplicate|obsolete, "kind",
// "state", "impact", "sev", "size", "of", "evidence", "reason"}. A live ticket
// gets its kind:/state:/impact:/sev: labels replaced by the row's and a triage
// note; a closed one moves to done with a resolution: label and a note saying
// why. Only backlog and next tickets are touched; other rows are reported and
// skipped. Every row is validated before anything is written.
'use strict';
const fs = require('fs');
const lib = require('./lib');

const AXES = ['kind', 'state', 'impact', 'sev'];
const CLOSE = ['done-elsewhere', 'duplicate', 'obsolete'];
const TRIAGE_PREFIXES = [...AXES, 'resolution'];

function rowLabels(r) {
  const out = AXES.filter((a) => r[a]).map((a) => `${a}:${r[a]}`);
  if (CLOSE.includes(r.verdict)) out.push(`resolution:${r.verdict}`);
  return out;
}

function noteFor(r) {
  const date = lib.today();
  const size = r.size ? ` Size ${r.size}.` : '';
  const ev = r.evidence ? ` Evidence: ${r.evidence}` : '';
  if (r.verdict === 'live') return `Triage (D3799, ${date}): ${r.reason}${size}${ev}`;
  const of = r.of ? ` (${r.of})` : '';
  return `Closed by triage (D3799, ${date}), ${r.verdict}${of}: ${r.reason}${ev}`;
}

function main(argv) {
  const file = argv.find((a) => !a.startsWith('--'));
  const dry = argv.includes('--dry-run');
  if (!file) throw new lib.BoardError('usage: board/apply-triage.js ROWS.jsonl [--dry-run]');
  const rows = fs.readFileSync(file, 'utf8').split('\n').filter((l) => l.trim()).map((l, i) => {
    try { return JSON.parse(l); } catch (e) { throw new lib.BoardError(`line ${i + 1}: ${e.message}`); }
  });
  for (const r of rows) {
    if (!Number.isInteger(r.id)) throw new lib.BoardError(`row without an integer id: ${JSON.stringify(r)}`);
    if (!['live', ...CLOSE].includes(r.verdict)) throw new lib.BoardError(`SW-${r.id}: unknown verdict ${r.verdict}`);
    if (!r.reason) throw new lib.BoardError(`SW-${r.id}: no reason`);
    if (r.verdict === 'live' && !(r.kind && r.impact)) throw new lib.BoardError(`SW-${r.id}: live without kind or impact`);
    const bad = lib.labelWarnings(rowLabels(r));
    if (bad.length) throw new lib.BoardError(`SW-${r.id}: ${bad.join('; ')}`);
  }
  const counts = { labelled: 0, closed: 0, skipped: [] };
  const apply = (d) => {
    for (const r of rows) {
      const t = d.tickets.find((x) => x.id === r.id);
      if (!t || !['backlog', 'next'].includes(t.status)) { counts.skipped.push(`SW-${r.id} (${t ? t.status : 'not on the board'})`); continue; }
      const kept = t.labels.filter((l) => !TRIAGE_PREFIXES.includes(l.split(':')[0]) || !l.includes(':'));
      const fields = { labels: [...kept, ...rowLabels(r)] };
      if (CLOSE.includes(r.verdict)) { fields.status = 'done'; counts.closed += 1; } else counts.labelled += 1;
      lib.editTicket(d, r.id, fields);
      lib.noteTicket(d, r.id, noteFor(r));
    }
  };
  if (dry) apply(lib.load(lib.defaultFile())); else lib.update(apply);
  console.log(`${dry ? '(dry run) ' : ''}${counts.labelled} labelled, ${counts.closed} closed, ${counts.skipped.length} skipped${counts.skipped.length ? ': ' + counts.skipped.join(', ') : ''}`);
  return 0;
}

try { process.exitCode = main(process.argv.slice(2)); } catch (e) {
  if (!(e instanceof lib.BoardError)) throw e;
  console.error(`apply-triage: ${e.message}`);
  process.exitCode = 1;
}
