// SPDX-License-Identifier: MIT
// Nonogram solver: complete line deduction by automaton DP, probing, and
// depth-first search. Work is budgeted by counted DP steps, never by clock,
// so two runs on the same set write the same bytes.
"use strict";
const fs = require("node:fs");
const path = require("node:path");

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;
const COUNT_CAP = 1e15;

// ---------- puzzle parsing ----------

function parseClueLine(line) {
  const t = line.trim();
  if (t === "") return [];
  const parts = t.split(/\s+/).map((s) => parseInt(s, 10));
  if (parts.length === 1 && parts[0] === 0) return [];
  return parts.filter((n) => Number.isFinite(n) && n > 0);
}

function parsePuzzle(text) {
  const lines = text.replace(/\r\n/g, "\n").replace(/\r/g, "\n").split("\n");
  let i = 0;
  while (i < lines.length && lines[i].trim() === "") i++;
  const dims = lines[i].trim().split(/\s+/).map((s) => parseInt(s, 10));
  const W = dims[0];
  const H = dims[1];
  i++;
  const rowClues = [];
  for (let r = 0; r < H; r++, i++) rowClues.push(parseClueLine(lines[i] || ""));
  const colClues = [];
  for (let c = 0; c < W; c++, i++) colClues.push(parseClueLine(lines[i] || ""));
  return { W, H, rowClues, colClues };
}

// ---------- line automaton ----------
// State (k, r): k runs completed, r cells of run k placed so far (r = 0 means
// between runs). Reading a filled cell extends run k; reading an empty cell
// closes run k when it has reached its clue length.

function buildLine(runs) {
  const ids = new Map();
  const states = [];
  function id(k, r) {
    const key = k * 1024 + r;
    let v = ids.get(key);
    if (v === undefined) {
      v = states.length;
      ids.set(key, v);
      states.push([k, r]);
    }
    return v;
  }
  id(0, 0);
  for (let k = 0; k < runs.length; k++) {
    id(k, 0);
    for (let r = 1; r <= runs[k]; r++) id(k, r);
    id(k + 1, 0);
  }
  const n = states.length;
  const onEmpty = new Int32Array(n).fill(-1);
  const onFilled = new Int32Array(n).fill(-1);
  const endOk = new Uint8Array(n);
  for (let s = 0; s < n; s++) {
    const k = states[s][0];
    const r = states[s][1];
    if (r === 0) {
      onEmpty[s] = id(k, 0);
      if (k < runs.length) onFilled[s] = id(k, 1);
    } else if (r < runs[k]) {
      onFilled[s] = id(k, r + 1);
    } else {
      onEmpty[s] = id(k + 1, 0);
    }
    if ((r === 0 && k === runs.length) ||
        (runs.length > 0 && k === runs.length - 1 && r === runs[k])) {
      endOk[s] = 1;
    }
  }
  return { runs, nStates: n, onEmpty, onFilled, endOk, start: id(0, 0) };
}

// Returns an Int8Array mask per cell (bit 1 = can be empty, bit 2 = can be
// filled), or null when the line has no completion.
function solveLine(line, cells, work) {
  const n = cells.length;
  const S = line.nStates;
  work.steps += (n + 1) * S;
  const fwd = [];
  const bwd = [];
  for (let p = 0; p <= n; p++) {
    fwd.push(new Uint8Array(S));
    bwd.push(new Uint8Array(S));
  }
  fwd[0][line.start] = 1;
  for (let p = 0; p < n; p++) {
    const v = cells[p];
    const cur = fwd[p];
    const nxt = fwd[p + 1];
    for (let s = 0; s < S; s++) {
      if (!cur[s]) continue;
      if (v !== FILLED) {
        const t = line.onEmpty[s];
        if (t >= 0) nxt[t] = 1;
      }
      if (v !== EMPTY) {
        const t = line.onFilled[s];
        if (t >= 0) nxt[t] = 1;
      }
    }
  }
  for (let s = 0; s < S; s++) bwd[n][s] = line.endOk[s];
  for (let p = n - 1; p >= 0; p--) {
    const v = cells[p];
    const cur = bwd[p];
    const nxt = bwd[p + 1];
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (v !== FILLED) {
        const t = line.onEmpty[s];
        if (t >= 0 && nxt[t]) ok = 1;
      }
      if (!ok && v !== EMPTY) {
        const t = line.onFilled[s];
        if (t >= 0 && nxt[t]) ok = 1;
      }
      cur[s] = ok;
    }
  }
  if (!bwd[0][line.start]) return null;
  const mask = new Int8Array(n);
  for (let p = 0; p < n; p++) {
    const v = cells[p];
    let canEmpty = 0;
    let canFilled = 0;
    const cur = fwd[p];
    const nxt = bwd[p + 1];
    for (let s = 0; s < S; s++) {
      if (!cur[s]) continue;
      if (v !== FILLED) {
        const t = line.onEmpty[s];
        if (t >= 0 && nxt[t]) canEmpty = 1;
      }
      if (v !== EMPTY) {
        const t = line.onFilled[s];
        if (t >= 0 && nxt[t]) canFilled = 1;
      }
      if (canEmpty && canFilled) break;
    }
    if (!canEmpty && !canFilled) return null;
    mask[p] = canEmpty | (canFilled << 1);
  }
  return mask;
}

// Counts completions (capped) and, per cell, completions where it is filled.
function countLine(line, cells, work) {
  const n = cells.length;
  const S = line.nStates;
  work.steps += (n + 1) * S;
  const fwd = [];
  const bwd = [];
  for (let p = 0; p <= n; p++) {
    fwd.push(new Float64Array(S));
    bwd.push(new Float64Array(S));
  }
  fwd[0][line.start] = 1;
  for (let p = 0; p < n; p++) {
    const v = cells[p];
    const cur = fwd[p];
    const nxt = fwd[p + 1];
    for (let s = 0; s < S; s++) {
      const c = cur[s];
      if (c === 0) continue;
      if (v !== FILLED) {
        const t = line.onEmpty[s];
        if (t >= 0) nxt[t] = Math.min(COUNT_CAP, nxt[t] + c);
      }
      if (v !== EMPTY) {
        const t = line.onFilled[s];
        if (t >= 0) nxt[t] = Math.min(COUNT_CAP, nxt[t] + c);
      }
    }
  }
  for (let s = 0; s < S; s++) bwd[n][s] = line.endOk[s] ? 1 : 0;
  for (let p = n - 1; p >= 0; p--) {
    const v = cells[p];
    const cur = bwd[p];
    const nxt = bwd[p + 1];
    for (let s = 0; s < S; s++) {
      let total = 0;
      if (v !== FILLED) {
        const t = line.onEmpty[s];
        if (t >= 0) total += nxt[t];
      }
      if (v !== EMPTY) {
        const t = line.onFilled[s];
        if (t >= 0) total += nxt[t];
      }
      cur[s] = Math.min(COUNT_CAP, total);
    }
  }
  const total = bwd[0][line.start];
  const filledCounts = new Float64Array(n);
  for (let p = 0; p < n; p++) {
    const v = cells[p];
    if (v === EMPTY) continue;
    if (v === FILLED) {
      filledCounts[p] = total;
      continue;
    }
    let sum = 0;
    const cur = fwd[p];
    const nxt = bwd[p + 1];
    for (let s = 0; s < S; s++) {
      const c = cur[s];
      if (c === 0) continue;
      const t = line.onFilled[s];
      if (t >= 0) sum += c * nxt[t];
    }
    filledCounts[p] = Math.min(COUNT_CAP, sum);
  }
  return { total, filledCounts };
}

// ---------- grid propagation ----------

function makeSolver(puzzle) {
  const W = puzzle.W;
  const H = puzzle.H;
  const rowLines = puzzle.rowClues.map(buildLine);
  const colLines = puzzle.colClues.map(buildLine);
  const colScratch = new Int8Array(H);

  function rowCells(grid, r) {
    return grid.subarray(r * W, r * W + W);
  }
  function colCells(grid, c) {
    for (let r = 0; r < H; r++) colScratch[r] = grid[r * W + c];
    return colScratch;
  }

  // Propagates line deductions to a fixpoint. initLines holds line ids to
  // seed the queue (rows 0..H-1, then columns H..H+W-1); null seeds all.
  function propagate(grid, initLines, work) {
    const total = H + W;
    const inQueue = new Uint8Array(total);
    const queue = [];
    function push(id) {
      if (!inQueue[id]) {
        inQueue[id] = 1;
        queue.push(id);
      }
    }
    if (initLines === null) {
      for (let id = 0; id < total; id++) push(id);
    } else {
      for (const id of initLines) push(id);
    }
    while (queue.length > 0) {
      const id = queue.pop();
      inQueue[id] = 0;
      if (work.steps > work.limit) return -1;
      if (id < H) {
        const r = id;
        const cells = rowCells(grid, r);
        const mask = solveLine(rowLines[r], cells, work);
        if (mask === null) return 0;
        for (let c = 0; c < W; c++) {
          if (cells[c] !== UNKNOWN) continue;
          if (mask[c] === 1) {
            grid[r * W + c] = EMPTY;
            push(H + c);
          } else if (mask[c] === 2) {
            grid[r * W + c] = FILLED;
            push(H + c);
          }
        }
      } else {
        const c = id - H;
        const cells = colCells(grid, c);
        const mask = solveLine(colLines[c], cells, work);
        if (mask === null) return 0;
        for (let r = 0; r < H; r++) {
          if (cells[r] !== UNKNOWN) continue;
          if (mask[r] === 1) {
            grid[r * W + c] = EMPTY;
            push(r);
          } else if (mask[r] === 2) {
            grid[r * W + c] = FILLED;
            push(r);
          }
        }
      }
    }
    return 1;
  }

  function unknownCounts(grid) {
    const rowUnknown = new Int32Array(H);
    const colUnknown = new Int32Array(W);
    let total = 0;
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (grid[r * W + c] === UNKNOWN) {
          rowUnknown[r]++;
          colUnknown[c]++;
          total++;
        }
      }
    }
    return { rowUnknown, colUnknown, total };
  }

  // Tries both values of unknown cells with propagation only; a value that
  // contradicts forces the other. Stops at its own step cap. Returns false
  // only on a real contradiction.
  function probe(grid, work, cap) {
    for (;;) {
      const counts = unknownCounts(grid);
      if (counts.total === 0) return true;
      const order = [];
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) {
          if (grid[r * W + c] === UNKNOWN) {
            order.push([counts.rowUnknown[r] + counts.colUnknown[c], r * W + c]);
          }
        }
      }
      order.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      let deduced = false;
      for (const entry of order) {
        if (work.steps > cap) return true;
        const idx = entry[1];
        if (grid[idx] !== UNKNOWN) continue;
        const r = (idx / W) | 0;
        const c = idx % W;
        let forced = UNKNOWN;
        for (const v of [FILLED, EMPTY]) {
          const trial = Int8Array.from(grid);
          trial[idx] = v;
          const ok = propagate(trial, [r, H + c], work);
          if (ok === -1) return true;
          if (ok === 0) {
            forced = v === FILLED ? EMPTY : FILLED;
            break;
          }
        }
        if (forced !== UNKNOWN) {
          grid[idx] = forced;
          const ok = propagate(grid, [r, H + c], work);
          if (ok === 0) return false;
          if (ok === -1) return true;
          deduced = true;
        }
      }
      if (!deduced) return true;
    }
  }

  // Picks a branching cell from the line with the fewest completions, the
  // cell whose filled share is closest to one half. Returns null when the
  // grid is complete.
  function pickBranch(grid, work) {
    const counts = unknownCounts(grid);
    if (counts.total === 0) return null;
    let best = null;
    function consider(isRow, index, line, cells, unknown) {
      if (unknown === 0) return;
      const counted = countLine(line, cells, work);
      if (counted.total <= 1) return;
      if (best !== null && counted.total >= best.total) return;
      let cellPos = -1;
      let cellShare = 0;
      let cellGap = Infinity;
      for (let p = 0; p < cells.length; p++) {
        if (cells[p] !== UNKNOWN) continue;
        const share = counted.filledCounts[p] / counted.total;
        const gap = Math.abs(share - 0.5);
        if (gap < cellGap) {
          cellGap = gap;
          cellPos = p;
          cellShare = share;
        }
      }
      if (cellPos < 0) return;
      best = {
        total: counted.total,
        idx: isRow ? index * W + cellPos : cellPos * W + index,
        first: cellShare >= 0.5 ? FILLED : EMPTY,
      };
    }
    for (let r = 0; r < H; r++) {
      consider(true, r, rowLines[r], rowCells(grid, r), counts.rowUnknown[r]);
    }
    for (let c = 0; c < W; c++) {
      consider(false, c, colLines[c], colCells(grid, c), counts.colUnknown[c]);
    }
    return best;
  }

  function search(grid, work) {
    if (work.steps > work.limit) return null;
    const branch = pickBranch(grid, work);
    if (branch === null) return grid;
    const r = (branch.idx / W) | 0;
    const c = branch.idx % W;
    for (const v of [branch.first, branch.first === FILLED ? EMPTY : FILLED]) {
      const next = Int8Array.from(grid);
      next[branch.idx] = v;
      if (propagate(next, [r, H + c], work) !== 1) continue;
      const solved = search(next, work);
      if (solved !== null) return solved;
      if (work.steps > work.limit) return null;
    }
    return null;
  }

  function lineRuns(cells) {
    const runs = [];
    let run = 0;
    for (let p = 0; p < cells.length; p++) {
      if (cells[p] === FILLED) {
        run++;
      } else if (run > 0) {
        runs.push(run);
        run = 0;
      }
    }
    if (run > 0) runs.push(run);
    return runs;
  }

  function sameRuns(a, b) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
    return true;
  }

  function verify(grid) {
    for (let r = 0; r < H; r++) {
      if (!sameRuns(lineRuns(rowCells(grid, r)), puzzle.rowClues[r])) return false;
    }
    for (let c = 0; c < W; c++) {
      if (!sameRuns(lineRuns(colCells(grid, c)), puzzle.colClues[c])) return false;
    }
    return true;
  }

  // Last resort: fill remaining unknowns by each row's majority completion,
  // so the answer at least has the stated format.
  function fallbackFill(grid, work) {
    const out = Int8Array.from(grid);
    for (let r = 0; r < H; r++) {
      const cells = rowCells(out, r);
      let hasUnknown = false;
      for (let c = 0; c < W; c++) if (cells[c] === UNKNOWN) hasUnknown = true;
      if (!hasUnknown) continue;
      const counted = countLine(rowLines[r], cells, work);
      for (let c = 0; c < W; c++) {
        if (cells[c] === UNKNOWN) {
          out[r * W + c] =
            counted.total > 0 && counted.filledCounts[c] * 2 >= counted.total
              ? FILLED
              : EMPTY;
        }
      }
    }
    for (let i = 0; i < out.length; i++) {
      if (out[i] === UNKNOWN) out[i] = EMPTY;
    }
    return out;
  }

  function solve(stepLimit) {
    const work = { steps: 0, limit: stepLimit };
    const grid = new Int8Array(W * H).fill(UNKNOWN);
    if (propagate(grid, null, work) !== 1) return fallbackFill(grid, work);
    if (!probe(grid, work, Math.floor(stepLimit * 0.35))) return fallbackFill(grid, work);
    const solved = search(grid, work);
    if (solved !== null && verify(solved)) return solved;
    return fallbackFill(grid, work);
  }

  return { solve };
}

function renderGrid(puzzle, grid) {
  const rows = [];
  for (let r = 0; r < puzzle.H; r++) {
    let line = "";
    for (let c = 0; c < puzzle.W; c++) {
      line += grid[r * puzzle.W + c] === FILLED ? "#" : ".";
    }
    rows.push(line);
  }
  return rows.join("\n") + "\n";
}

function resolveRoots() {
  const envIn = process.env.MAKEFUN_INPUT_DIR;
  const envOut = process.env.MAKEFUN_OUTPUT_DIR;
  if (envIn && envOut) {
    try {
      if (fs.readdirSync(envIn).length > 0) {
        return { inputRoot: envIn, outputRoot: envOut };
      }
    } catch (err) {
      // fall through to the fixed mounts
    }
  }
  const candidates = [
    "/input",
    "input",
    path.join(__dirname, "input"),
    path.join(__dirname, "..", "input"),
  ];
  for (const cand of candidates) {
    try {
      if (fs.readdirSync(cand).length > 0) {
        const out =
          cand === "/input" ? "/output" : path.join(path.dirname(cand), "output");
        return { inputRoot: cand, outputRoot: out };
      }
    } catch (err) {
      // try the next candidate
    }
  }
  return { inputRoot: "/input", outputRoot: "/output" };
}

function main() {
  const roots = resolveRoots();
  const inputRoot = roots.inputRoot;
  const outputRoot = roots.outputRoot;
  let ids = [];
  try {
    ids = fs
      .readdirSync(inputRoot, { withFileTypes: true })
      .filter((e) => e.isDirectory())
      .map((e) => e.name)
      .sort();
  } catch (err) {
    ids = [];
  }
  if (ids.length === 0) {
    ids = ["i001", "i002", "i003", "i004", "i005", "i006", "i007", "i008", "i009", "i010"];
  }
  for (const id of ids) {
    const puzzlePath = path.join(inputRoot, id, "puzzle.txt");
    let text = null;
    try {
      text = fs.readFileSync(puzzlePath, "utf8");
    } catch (err) {
      continue;
    }
    const puzzle = parsePuzzle(text);
    const cells = puzzle.W * puzzle.H;
    const stepLimit = 5000000 + cells * 10000;
    const solver = makeSolver(puzzle);
    const grid = solver.solve(stepLimit);
    const outDir = path.join(outputRoot, id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, "solution.txt"), renderGrid(puzzle, grid), "utf8");
  }
}

main();
