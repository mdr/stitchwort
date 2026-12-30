// A link with a line (`#…:line`) into a project whose load didn't finish
// (openFromHash() in web/index.html), run in node: the function is cut out of
// the page's module script and evaluated over stand-ins for what it calls.
// Run with `node --test web/tests/line-links.test.mjs`.
import test from "node:test";
import assert from "node:assert";
import { readFileSync } from "node:fs";

const html = readFileSync(new URL("../index.html", import.meta.url), "utf8");
const from = html.indexOf("async function openFromHash(hash)");
const to = html.indexOf("/** Adds the project's days to the Example dropdown");
assert.ok(from > 0 && to > from, "openFromHash() not found in web/index.html");

/** The lines shown for the link `aoc:1` line 12, when loading it leaves `after` as the open project. */
async function shown(after, { before = null, stillLoading = false } = {}) {
  const lines = [];
  const page = new Function("lines", "after", "before", "stillLoading", `
    let project = before, loads = 0, loadingProject = false;
    const linkNotice = {};
    const idForHash = async () => "aoc:1";
    const projectOfId = (id) => id.split(":")[0];
    const lineLinkOf = () => ({ entry: "aoc/two", path: null, line: 12 });
    const loadExample = async () => { loads++; project = after; loadingProject = stillLoading; };
    // Reads the open project, as the page's does.
    const showLinkedLine = (id, path, line) => lines.push([project.name, project.day, line]);
    ${html.slice(from, to).replace(/\/\*\*\s*$/, "")}
    return openFromHash;`)(lines, after, before, stillLoading);
  await page("aoc/two:12");
  return lines;
}

const aoc = { name: "aoc", day: 1 };

test("a line link shows its line once its project is open", async () => {
  assert.deepStrictEqual(await shown(aoc), [["aoc", 1, 12]]);
});

test("a line link whose load failed shows nothing", async () => {
  // Nothing was open before, or another day was, and stays.
  assert.deepStrictEqual(await shown(null), []);
  assert.deepStrictEqual(await shown({ name: "aoc", day: 0 }, { before: { name: "aoc", day: 0 } }), []);
});

test("a line link overtaken by another choice shows nothing in what was opened instead", async () => {
  assert.deepStrictEqual(await shown({ name: "sf", day: 1 }), []);
  assert.deepStrictEqual(await shown(null), []);
  // The other load is still on its way, over the day the link names.
  assert.deepStrictEqual(await shown(aoc, { before: aoc, stillLoading: true }), []);
});
