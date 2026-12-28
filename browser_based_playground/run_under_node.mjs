import { createRequire } from "node:module";
import { readFileSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";

const [built, out, ...programs] = process.argv.slice(2);
createRequire(import.meta.url)(join(built, "playground.bc.wasm.js"));
const deadline = Date.now() + 8000;
while (!globalThis.kavaPlayground) {
  if (Date.now() > deadline) throw new Error("the playground's wasm did not start within 8 seconds");
  await new Promise((ready) => setTimeout(ready, 10));
}
for (const program of programs) {
  const { pieces, status } = globalThis.kavaPlayground.run(readFileSync(program, "utf8"));
  const name = basename(program, ".kava");
  writeFileSync(join(out, `${name}.page`), pieces.map((piece) => piece.text).join(""));
  writeFileSync(join(out, `${name}.page_status`), String(status));
}
