const LOAD_TIMEOUT_MS = 8000;
const programs = document.getElementById("programs");
const source = document.getElementById("source");
const run = document.getElementById("run");
const output = document.getElementById("output");
const ending = document.getElementById("ending");
const canvas = document.getElementById("canvas");
const pen = canvas.getContext("2d");
const showPascal = document.getElementById("show-pascal");
const pascalDialog = document.getElementById("pascal");
const pascalText = document.getElementById("pascal-text");
const drawing = document.getElementById("drawing");
const consolePane = document.getElementById("console");

function show(drew, wrote) {
  drawing.hidden = !drew;
  consolePane.hidden = !wrote;
}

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
    pen.clearRect(0, 0, canvas.width, canvas.height);
    show(false, false);
  };
  programs.addEventListener("change", choose);
  choose();
  const kava = await compiler();
  const go = () => {
    output.textContent = "";
    pen.clearRect(0, 0, canvas.width, canvas.height);
    ending.textContent = "running…";
    try {
      const { pieces, status } = kava.run(source.value);
      let text = "";
      pen.strokeStyle = "black";
      pen.lineWidth = 1;
      for (const piece of pieces) {
        if (piece.line) {
          const [x1, y1, x2, y2] = piece.line;
          pen.beginPath();
          pen.moveTo(x1, y1);
          pen.lineTo(x2, y2);
          pen.stroke();
        } else text += piece.text;
      }
      output.textContent = text;
      show(pieces.some((piece) => piece.line), text !== "");
      ending.textContent = `exit status ${status}`;
    } catch (e) {
      ending.textContent = `the playground itself failed: ${e.message ?? e}`;
    }
  };
  run.addEventListener("click", go);
  showPascal.addEventListener("click", () => {
    try {
      const { text } = kava.pascal(source.value);
      pascalText.textContent = text;
    } catch (e) {
      pascalText.textContent = `the playground itself failed: ${e.message ?? e}`;
    }
    pascalDialog.showModal();
  });
  document.getElementById("close-pascal").addEventListener("click", () => pascalDialog.close());
  source.addEventListener("keydown", (e) => {
    if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) {
      e.preventDefault();
      go();
    }
  });
  run.disabled = false;
  showPascal.disabled = false;
  ending.textContent = "ready (Ctrl+Enter runs)";
} catch (e) {
  ending.textContent = `the playground failed to load: ${e.message ?? e}`;
}
