const LOAD_TIMEOUT_MS = 8000;
const programs = document.getElementById("programs");
const source = document.getElementById("source");
const run = document.getElementById("run");
const output = document.getElementById("output");
const ending = document.getElementById("ending");

function compiler() {
  const deadline = Date.now() + LOAD_TIMEOUT_MS;
  return new Promise((ready, failed) => {
    const look = () => {
      if (globalThis.kavaPlayground) ready(globalThis.kavaPlayground);
      else if (Date.now() > deadline) failed(new Error(`the compiler did not start within ${LOAD_TIMEOUT_MS / 1000} seconds`));
      else setTimeout(look, 20);
    };
    look();
  });
}

try {
  const { PROGRAMS } = await import("./programs.js");
  for (const [i, { title }] of PROGRAMS.entries()) programs.add(new Option(title, String(i)));
  const choose = () => {
    source.value = PROGRAMS[Number(programs.value)].source;
    output.textContent = "";
    ending.textContent = "";
  };
  programs.addEventListener("change", choose);
  choose();
  const kava = await compiler();
  const go = () => {
    output.textContent = "";
    ending.textContent = "running…";
    try {
      const { text, status } = kava.run(source.value);
      output.textContent = text;
      ending.textContent = `exit status ${status}`;
    } catch (e) {
      ending.textContent = `the playground itself failed: ${e.message ?? e}`;
    }
  };
  run.addEventListener("click", go);
  source.addEventListener("keydown", (e) => {
    if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) {
      e.preventDefault();
      go();
    }
  });
  run.disabled = false;
  ending.textContent = "ready (Ctrl+Enter runs)";
} catch (e) {
  ending.textContent = `the playground failed to load: ${e.message ?? e}`;
}
