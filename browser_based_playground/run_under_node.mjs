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
const drawn = (word) => (word === "nan" ? NaN : word === "inf" ? Infinity : word === "-inf" ? -Infinity : Number(word));

function heldLine(program, piece) {
  const words = piece.text.trimEnd().split(" ");
  const same = words.length === 5 && words[0] === "line" && piece.line.length === 4 && piece.line.every((n, k) => Object.is(n, drawn(words[k + 1])));
  if (!same) throw new Error(`${program}: a line piece draws [${piece.line}] but its text is ${JSON.stringify(piece.text)}`);
}

for (const program of programs) {
  const { pieces, status } = globalThis.kavaPlayground.run(readFileSync(program, "utf8"));
  for (const piece of pieces) if (piece.line) heldLine(program, piece);
  const name = basename(program, ".kava");
  writeFileSync(join(out, `${name}.page`), pieces.map((piece) => piece.text).join(""));
  writeFileSync(join(out, `${name}.page_status`), String(status));
  writeFileSync(join(out, `${name}.page_pascal`), globalThis.kavaPlayground.pascal(readFileSync(program, "utf8")).text);
  const code = globalThis.kavaPlayground.vm(readFileSync(program, "utf8"));
  if (code !== null) writeFileSync(join(out, `${name}.page_kvm`), Buffer.from(code, "latin1"));
}
