// Serves web/ for `web/serve.sh`:  node web/serve.mjs PORT
// PORT 0 lets the system pick one.

import { createServer } from "node:net";
import { dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { staticServer } from "./static-server.mjs";

const HOST = "127.0.0.1";
const port = Number(process.argv[2]);
if (!/^\d+$/.test(process.argv[2] ?? "") || port > 65535) {
  console.error(`PORT is ${JSON.stringify(process.argv[2])}: it has to be a number from 0 to 65535`);
  process.exit(1);
}

const isFree = (candidate) => new Promise((ok) => {
  const probe = createServer();
  probe.once("error", () => ok(false));
  probe.listen(candidate, HOST, () => probe.close(() => ok(true)));
});

/** The first free port above `taken`, if one of the next hundred is. */
async function freeAbove(taken) {
  for (let candidate = taken + 1; candidate <= Math.min(taken + 100, 65535); candidate++) {
    if (await isFree(candidate)) return candidate;
  }
  return null;
}

const server = staticServer(dirname(fileURLToPath(import.meta.url)));
server.on("error", async (error) => {
  if (error.code !== "EADDRINUSE") throw error;
  const free = await freeAbove(port);
  console.error(`Port ${port} is taken.` +
    (free === null ? " Choose another: PORT=… ./web/serve.sh --no-build" : ` ${free} is free: PORT=${free} ./web/serve.sh --no-build`));
  process.exit(1);
});
server.listen(port, HOST, () => {
  const address = `http://${HOST}:${server.address().port}`;
  console.log(`Playground:   ${address}/index.html`);
  console.log(`Stress tests: ${address}/stress.html`);
});
