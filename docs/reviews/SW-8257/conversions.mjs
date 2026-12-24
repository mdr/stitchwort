// node conversions.mjs OLD NEW: operations converted between rows, and time, in the JavaScript of
// examples/extract/effect-runtime.sw as two compilers wrote it (SW-8257). Each argument is the
// generated effect-runtime.js. Conversions are counted in a copy whose runtime counts where it
// calls a mapping's `inject`; times are of the module as it was written, the median of three.
import { readFileSync, writeFileSync, mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const load = async (text) => {
  const file = join(mkdtempSync(join(tmpdir(), "conversions-")), "m.mjs");
  writeFileSync(file, text);
  return import(pathToFileURL(file).href);
};
const calls = {
  askedIn: (m, xs) => m.askedIn(xs),
  emittedIn: (m, xs) => m.emittedIn(xs),
  searchedIn: (m, xs) => m.searchedIn(xs),
  countedIn: (m, xs) => m.countedIn(xs),
  askedChecked: (m, xs) => m.askedChecked(xs),
  countedChecked: (m, xs) => m.countedChecked(BigInt(xs.length + 1), xs),
};
const list = (n) => Array.from({ length: n }, (_, i) => BigInt(i));
for (const [which, path] of [["before", process.argv[2]], ["after", process.argv[3]]]) {
  const text = readFileSync(path, "utf8");
  const counting = text.replace("o: m.inject(o),", "o: (globalThis.converted++, m.inject(o)),");
  if (counting === text) throw new Error("the runtime's call of `inject` isn't where it was");
  const [plain, counted] = [await load(text), await load(counting)];
  for (const [name, call] of Object.entries(calls)) {
    globalThis.converted = 0;
    call(counted, list(1000));
    const xs = list(200000);
    call(plain, xs);
    const times = [0, 1, 2].map(() => {
      const start = performance.now();
      call(plain, xs);
      return performance.now() - start;
    }).sort((a, b) => a - b);
    console.log(`${which} ${name}: ${globalThis.converted} conversions for 1000 elements, ${(times[1] * 1e6 / xs.length).toFixed(0)} ns an element`);
  }
}
