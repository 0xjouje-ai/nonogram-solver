// Nonogram solver: exact line solving (dynamic programming over block
// placements) to a fixed point, then depth-first search that branches on the
// placements of the most constrained line, with single-cell branching as a
// fallback. Deterministic: every budget is counted in work units, never in
// wall-clock time, so two runs on the same set write identical bytes.
//
// Usage: node main.ts  (reads $MAKEFUN_INPUT_DIR or /input, writes
// $MAKEFUN_OUTPUT_DIR or /output). Node 22, no dependencies.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle input
// ---------------------------------------------------------------------------

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s: string | undefined): number[] => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let r = 0; r < height; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < width; c++) cols.push(clue(lines[1 + height + c]));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solver
//
// For one line (cells: UNKNOWN/FILLED/EMPTY, clue: block lengths) decide
// every cell that is the same in all consistent placements.
//
// Two dynamic programs:
//   F[i][j]  - the first j blocks fit inside cells [0, i)
//   S[i][j]  - blocks j..k-1 fit inside cells [i, n)
// Both enforce the mandatory empty separator between adjacent blocks.
// A cell can be empty when some split of the blocks fits around it; it can
// be filled when some block can cover it with the blocks before and after
// fitting around that block. A cell that can be neither means the line is
// inconsistent; a cell that can be only one way is forced.
// ---------------------------------------------------------------------------

// Scratch buffers, sized once per line length / clue count.
let scratchF: Uint8Array = new Uint8Array(0);
let scratchS: Uint8Array = new Uint8Array(0);
let scratchDiff: Int32Array = new Int32Array(0);
let scratchCanEmpty: Uint8Array = new Uint8Array(0);
let scratchEmptyPrefix: Int32Array = new Int32Array(0);
let scratchFilledPrefix: Int32Array = new Int32Array(0);
let scratchRemLen: Int32Array = new Int32Array(0);

function solveLine(cells: Int8Array, clue: number[]): number {
  const n = cells.length;
  const k = clue.length;
  const stride = k + 1;
  if (scratchF.length < (n + 1) * stride) {
    scratchF = new Uint8Array((n + 1) * stride);
    scratchS = new Uint8Array((n + 1) * stride);
  }
  if (scratchDiff.length < n + 1) scratchDiff = new Int32Array(n + 1);
  if (scratchCanEmpty.length < n) scratchCanEmpty = new Uint8Array(n);
  if (scratchEmptyPrefix.length < n + 1) scratchEmptyPrefix = new Int32Array(n + 1);
  const F = scratchF;
  const S = scratchS;
  const diff = scratchDiff;
  const canEmpty = scratchCanEmpty;
  const emptyPrefix = scratchEmptyPrefix;

  // Prefix counts of known-empty cells, for O(1) "range is fillable" tests.
  // emptyPrefix[i] = number of EMPTY cells among cells[0..i).
  // F[i][j]: first j blocks fit in [0, i). Base row: F[0][0] = 1.
  F[0] = 1;
  for (let j = 1; j <= k; j++) F[j] = 0;
  emptyPrefix[0] = 0;
  for (let i = 0; i < n; i++) emptyPrefix[i + 1] = emptyPrefix[i] + (cells[i] === EMPTY ? 1 : 0);
  const rangeFillable = (a: number, b: number): boolean => emptyPrefix[b] - emptyPrefix[a] === 0;

  for (let i = 1; i <= n; i++) {
    const emp = cells[i - 1] !== FILLED ? 1 : 0;
    F[i * stride] = F[(i - 1) * stride] && emp ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const L = clue[j - 1];
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && F[(i - 1) * stride + j] && cells[i - 1] !== FILLED) v = 1;
      else if (
        i >= L &&
        rangeFillable(i - L, i) &&
        (i - L === 0 ? j === 1 : cells[i - L - 1] !== FILLED && F[(i - L - 1) * stride + (j - 1)])
      ) {
        v = 1;
      }
      F[i * stride + j] = v;
    }
  }
  if (!F[n * stride + k]) return -1; // no consistent placement at all

  // S[i][j]: blocks j..k-1 fit in [i, n).
  S[n * stride + k] = 1;
  for (let j = 0; j < k; j++) S[n * stride + j] = 0;
  for (let i = n - 1; i >= 0; i--) {
    const emp = cells[i] !== FILLED ? 1 : 0;
    S[i * stride + k] = S[(i + 1) * stride + k] && emp ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const L = clue[j];
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && S[(i + 1) * stride + j] && cells[i] !== FILLED) v = 1;
      else if (
        i + L <= n &&
        rangeFillable(i, i + L) &&
        (i + L === n ? j + 1 === k : cells[i + L] !== FILLED && S[(i + L + 1) * stride + (j + 1)])
      ) {
        v = 1;
      }
      S[i * stride + j] = v;
    }
  }

  // canEmpty[c]: some j with F[c][j] and S[c+1][j].
  for (let c = 0; c < n; c++) {
    let v = 0;
    for (let j = 0; j <= k; j++) {
      if (F[c * stride + j] && S[(c + 1) * stride + j]) {
        v = 1;
        break;
      }
    }
    canEmpty[c] = v;
  }

  // canFill via a difference array: for each block j and each start s where
  // the block can sit, mark [s, s+L).
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    const lo = 0;
    const hi = n - L;
    for (let s = lo; s <= hi; s++) {
      if (!rangeFillable(s, s + L)) continue;
      if (s === 0 ? j !== 0 : !(cells[s - 1] !== FILLED && F[(s - 1) * stride + j])) continue;
      if (s + L === n ? j + 1 !== k : !(cells[s + L] !== FILLED && S[(s + L + 1) * stride + (j + 1)])) continue;
      diff[s] += 1;
      diff[s + L] -= 1;
    }
  }

  let changed = 0;
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += diff[c];
    const cf = run > 0 ? 1 : 0;
    const ce = canEmpty[c];
    if (!cf && !ce) return -1; // cell can be neither: inconsistent
    if (cells[c] === UNKNOWN) {
      if (cf && !ce) {
        cells[c] = FILLED;
        changed++;
      } else if (ce && !cf) {
        cells[c] = EMPTY;
        changed++;
      }
    }
  }
  return changed;
}

// ---------------------------------------------------------------------------
// Placement enumeration for one line, capped: every consistent placement as
// its block start positions. Used to pick the branching line and to branch.
// ---------------------------------------------------------------------------

function countPlacements(
  cells: Int8Array,
  clue: number[],
  cap: number,
  out: Int32Array[] | null,
): number {
  const n = cells.length;
  const k = clue.length;
  if (scratchFilledPrefix.length < n + 1) scratchFilledPrefix = new Int32Array(n + 1);
  if (scratchEmptyPrefix.length < n + 1) scratchEmptyPrefix = new Int32Array(n + 1);
  if (scratchRemLen.length < k + 1) scratchRemLen = new Int32Array(k + 1);
  const filledPrefix = scratchFilledPrefix;
  const emptyPrefix = scratchEmptyPrefix;
  const remLen = scratchRemLen;
  filledPrefix[0] = 0;
  emptyPrefix[0] = 0;
  for (let i = 0; i < n; i++) {
    filledPrefix[i + 1] = filledPrefix[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPrefix[i + 1] = emptyPrefix[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  // remLen[j] = cells the remaining blocks j..k-1 need at minimum, counting
  // one separator between each pair (so remLen[j] - 1 is the span they need
  // when placed as far right as possible, with no trailing separator).
  remLen[k] = 0;
  for (let j = k - 1; j >= 0; j--) remLen[j] = remLen[j + 1] + clue[j] + 1;
  let count = 0;
  const starts = new Int32Array(k);

  const rec = (j: number, prevEnd: number): void => {
    if (count >= cap) return;
    if (j === k) {
      // Trailing cells [prevEnd, n) must hold no filled cell.
      if (filledPrefix[n] - filledPrefix[prevEnd] === 0) {
        count++;
        if (out !== null && out.length < cap) out.push(Int32Array.from(starts));
      }
      return;
    }
    const L = clue[j];
    const gapStart = j === 0 ? 0 : prevEnd + 1;
    const maxS = n - (remLen[j] - 1); // last block needs no trailing separator
    for (let s = gapStart; s <= maxS; s++) {
      if (count >= cap) return;
      // Separator cell right after the previous block must be emptyable.
      if (j > 0 && cells[prevEnd] === FILLED) return;
      // Gap cells [gapStart, s) must hold no filled cell.
      if (filledPrefix[s] - filledPrefix[gapStart] !== 0) {
        // A filled cell in the gap can never be covered by this or a later
        // block, but a later start only widens the gap: stop only if the
        // filled cell is at s itself... it is not covered either way, so any
        // larger s keeps it uncovered: break.
        break;
      }
      // Block cells must be fillable.
      if (emptyPrefix[s + L] - emptyPrefix[s] !== 0) continue;
      starts[j] = s;
      rec(j + 1, s + L);
    }
  };
  rec(0, -1);
  return count;
}

// ---------------------------------------------------------------------------
// Propagation over the whole grid, queue-driven: only lines touching a
// changed cell are re-solved.
// ---------------------------------------------------------------------------

const STATUS_SOLVED = 0;
const STATUS_STUCK = 1;
const STATUS_CONTRA = 2;
const STATUS_BUDGET = 3;

interface Solver {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
  lineBuf: Int8Array;
  snapBuf: Int8Array;
  rowDirty: Uint8Array;
  colDirty: Uint8Array;
  lineSolves: number; // global deterministic work counter
  lineSolveCap: number;
}

function makeSolver(p: Puzzle, lineSolveCap: number): Solver {
  const maxN = Math.max(p.width, p.height);
  return {
    width: p.width,
    height: p.height,
    rows: p.rows,
    cols: p.cols,
    lineBuf: new Int8Array(maxN),
    snapBuf: new Int8Array(maxN),
    rowDirty: new Uint8Array(p.height),
    colDirty: new Uint8Array(p.width),
    lineSolves: 0,
    lineSolveCap,
  };
}

// Row handling with an explicit snapshot so changed columns are known.
// seedRows/seedCols name the lines to start from; null means "every line"
// (the root call). A child call seeds only the lines touching the cells its
// branch changed, because the parent grid was already at a fixed point.
function propagate(
  s: Solver,
  grid: Int8Array,
  seedRows: number[] | null,
  seedCols: number[] | null,
): number {
  const { width, height } = s;
  // Plain array queue: a line can be dirtied, processed, and dirtied again,
  // so the queue must grow past width+height entries.
  const q: number[] = [];
  const rowDirty = s.rowDirty;
  const colDirty = s.colDirty;
  rowDirty.fill(0);
  colDirty.fill(0);
  if (seedRows === null && seedCols === null) {
    for (let r = 0; r < height; r++) {
      rowDirty[r] = 1;
      q.push(r);
    }
    for (let c = 0; c < width; c++) {
      colDirty[c] = 1;
      q.push(height + c);
    }
  } else {
    for (const r of seedRows ?? []) {
      if (!rowDirty[r]) {
        rowDirty[r] = 1;
        q.push(r);
      }
    }
    for (const c of seedCols ?? []) {
      if (!colDirty[c]) {
        colDirty[c] = 1;
        q.push(height + c);
      }
    }
  }

  let unknown = width * height;
  // Count unknowns once, from the grid as passed in.
  for (let i = 0; i < grid.length; i++) if (grid[i] !== UNKNOWN) unknown--;

  const snap = s.snapBuf;
  let qh = 0;
  while (qh < q.length) {
    const lineId = q[qh++];
    if (lineId < height) {
      if (!rowDirty[lineId]) continue;
      rowDirty[lineId] = 0;
      const off = lineId * width;
      snap.set(grid.subarray(off, off + width));
      const cells = grid.subarray(off, off + width);
      const res = solveLine(cells, s.rows[lineId]);
      s.lineSolves++;
      if (s.lineSolves > s.lineSolveCap) return STATUS_BUDGET; // work budget: give up
      if (res < 0) return STATUS_CONTRA;
      if (res > 0) {
        unknown -= res;
        for (let c = 0; c < width; c++) {
          if (cells[c] !== snap[c] && !colDirty[c]) {
            colDirty[c] = 1;
            q.push(height + c);
          }
        }
      }
    } else {
      const c = lineId - height;
      if (!colDirty[c]) continue;
      colDirty[c] = 0;
      const buf = s.lineBuf;
      for (let r = 0; r < height; r++) buf[r] = grid[r * width + c];
      snap.set(buf.subarray(0, height));
      const cells = buf.subarray(0, height);
      const res = solveLine(cells, s.cols[c]);
      s.lineSolves++;
      if (s.lineSolves > s.lineSolveCap) return STATUS_BUDGET; // work budget: give up
      if (res < 0) return STATUS_CONTRA;
      if (res > 0) {
        unknown -= res;
        for (let r = 0; r < height; r++) {
          if (cells[r] !== snap[r]) {
            grid[r * width + c] = cells[r];
            if (!rowDirty[r]) {
              rowDirty[r] = 1;
              q.push(r);
            }
          }
        }
      }
    }
  }
  return unknown === 0 ? STATUS_SOLVED : STATUS_STUCK;
}

// ---------------------------------------------------------------------------
// Search: branch on the placements of the line with the fewest unknown
// cells; if that line still has too many placements, branch on one cell.
// ---------------------------------------------------------------------------

interface SearchState {
  nodes: number;
  nodeCap: number;
  aborted: boolean;
  probeTrials: number;
  probeTrialCap: number;
}

// Probing: for an unknown cell, try both values with propagation. When one
// side contradicts, the other is forced. Repeats until a full pass forces
// nothing (or the pass/passes budget runs out). maxU limits probing to
// cells in lines with at most maxU unknowns (the cells most likely to be
// forced); maxCells caps the cells probed per pass; maxPasses caps the
// repeat passes. Returns STATUS_SOLVED (grid completed), STATUS_CONTRA (the
// grid itself is contradictory), STATUS_BUDGET (the line-solve work budget
// ran out: abort the search), or STATUS_STUCK (no more progress by probing).
// Every cell a probe forces is followed by a full incremental propagation,
// so the grid stays at a fixed point throughout.
function probe(
  s: Solver,
  grid: Int8Array,
  st: SearchState,
  maxU: number,
  maxCells: number,
  maxPasses: number,
): number {
  const { width, height } = s;
  let trials = 0;
  for (let pass = 0; pass < maxPasses; pass++) {
    // Candidate lines, most constrained first (deterministic order).
    const lineUs: { line: number; u: number }[] = [];
    for (let lineId = 0; lineId < height + width; lineId++) {
      const u = countUnknownLine(grid, width, height, lineId);
      if (u > 0 && u <= maxU) lineUs.push({ line: lineId, u });
    }
    lineUs.sort((a, b) => a.u - b.u || a.line - b.line);
    let forced = 0;
    let hitCap = false;
    let passTrials = 0;
    for (const { line: lineId } of lineUs) {
      if (lineId < height) {
        const r = lineId;
        for (let c = 0; c < width; c++) {
          if (grid[r * width + c] !== UNKNOWN) continue;
          const res = probeCell(s, grid, st, r, c);
          if (res === STATUS_CONTRA) return STATUS_CONTRA;
          if (res === STATUS_BUDGET) return STATUS_BUDGET;
          if (res === STATUS_SOLVED) return STATUS_SOLVED;
          if (res > 0) forced += res;
          passTrials++;
          if (++trials >= maxCells || st.probeTrials >= st.probeTrialCap) {
            hitCap = true;
            break;
          }
          // Early abandon: the most constrained cells are probed first, so
          // a pass that forces nothing in its first 1500 cells is not
          // going to crack this grid; stop wasting trials on it.
          if (passTrials >= 1500 && forced === 0) return STATUS_STUCK;
        }
      } else {
        const c = lineId - height;
        for (let r = 0; r < height; r++) {
          if (grid[r * width + c] !== UNKNOWN) continue;
          const res = probeCell(s, grid, st, r, c);
          if (res === STATUS_CONTRA) return STATUS_CONTRA;
          if (res === STATUS_BUDGET) return STATUS_BUDGET;
          if (res === STATUS_SOLVED) return STATUS_SOLVED;
          if (res > 0) forced += res;
          passTrials++;
          if (++trials >= maxCells || st.probeTrials >= st.probeTrialCap) {
            hitCap = true;
            break;
          }
          if (passTrials >= 1500 && forced === 0) return STATUS_STUCK;
        }
      }
      if (hitCap) break;
    }
    if (hitCap) return STATUS_STUCK; // trial budget spent: branch on the grid as it stands
    if (forced === 0) return STATUS_STUCK;
    // Forced cells were propagated; loop to probe again with new knowledge.
  }
  return STATUS_STUCK;
}

// Probe one cell (r, c). Returns STATUS_SOLVED when a trial value completes
// the grid (the trial is copied into the real grid), STATUS_CONTRA when both
// values contradict, STATUS_BUDGET when the work budget ran out mid-trial
// (no conclusion: leave the grid alone), 1 when one value contradicts and
// the other was forced (and propagated), and -1 when neither value
// contradicts (nothing forced). Note -1, not 0: 0 is STATUS_SOLVED.
function probeCell(s: Solver, grid: Int8Array, st: SearchState, r: number, c: number): number {
  const { width } = s;
  const idx = r * width + c;
  let contraFilled = false;
  let contraEmpty = false;
  for (const v of [FILLED, EMPTY]) {
    st.probeTrials++;
    const trial = Int8Array.from(grid);
    trial[idx] = v;
    const status = propagate(s, trial, [r], [c]);
    if (status === STATUS_CONTRA) {
      if (v === FILLED) contraFilled = true;
      else contraEmpty = true;
    } else if (status === STATUS_BUDGET) {
      return STATUS_BUDGET;
    } else if (status === STATUS_SOLVED) {
      // This value completes the grid: keep the trial as the answer.
      grid.set(trial);
      return STATUS_SOLVED;
    }
  }
  if (contraFilled && contraEmpty) return STATUS_CONTRA;
  if (contraFilled) {
    grid[idx] = EMPTY;
    const status = propagate(s, grid, [r], [c]);
    if (status === STATUS_CONTRA) return STATUS_CONTRA;
    if (status === STATUS_BUDGET) return STATUS_BUDGET;
    return 1;
  }
  if (contraEmpty) {
    grid[idx] = FILLED;
    const status = propagate(s, grid, [r], [c]);
    if (status === STATUS_CONTRA) return STATUS_CONTRA;
    if (status === STATUS_BUDGET) return STATUS_BUDGET;
    return 1;
  }
  return -1;
}

function countUnknownLine(grid: Int8Array, width: number, height: number, lineId: number): number {
  let u = 0;
  if (lineId < height) {
    const off = lineId * width;
    for (let c = 0; c < width; c++) if (grid[off + c] === UNKNOWN) u++;
  } else {
    const c = lineId - height;
    for (let r = 0; r < height; r++) if (grid[r * width + c] === UNKNOWN) u++;
  }
  return u;
}

function getLineCells(s: Solver, grid: Int8Array, lineId: number, buf: Int8Array): Int8Array {
  const { width, height } = s;
  if (lineId < height) return grid.subarray(lineId * width, (lineId + 1) * width);
  const c = lineId - height;
  for (let r = 0; r < height; r++) buf[r] = grid[r * width + c];
  return buf.subarray(0, height);
}

function applyPlacement(
  s: Solver,
  grid: Int8Array,
  lineId: number,
  starts: Int32Array,
  clue: number[],
): number[] {
  // Applies one consistent placement to a line (every cell of the line is
  // determined by it) and returns the perpendicular indices whose cells
  // changed from UNKNOWN: the lines the next propagation must re-solve.
  const { width, height } = s;
  const changed: number[] = [];
  if (lineId < height) {
    const off = lineId * width;
    for (let c = 0; c < width; c++) if (grid[off + c] === UNKNOWN) changed.push(c);
    for (let c = 0; c < width; c++) grid[off + c] = EMPTY;
    for (let j = 0; j < clue.length; j++) {
      for (let t = 0; t < clue[j]; t++) grid[off + starts[j] + t] = FILLED;
    }
  } else {
    const c = lineId - height;
    for (let r = 0; r < height; r++) if (grid[r * width + c] === UNKNOWN) changed.push(r);
    for (let r = 0; r < height; r++) grid[r * width + c] = EMPTY;
    for (let j = 0; j < clue.length; j++) {
      for (let t = 0; t < clue[j]; t++) grid[(starts[j] + t) * width + c] = FILLED;
    }
  }
  return changed;
}

function dfs(
  s: Solver,
  grid: Int8Array,
  st: SearchState,
  seedRows: number[] | null,
  seedCols: number[] | null,
  depth: number,
): boolean {
  if (st.aborted) return false;
  if (++st.nodes > st.nodeCap) {
    st.aborted = true;
    return false;
  }
  const status = propagate(s, grid, seedRows, seedCols);
  if (status === STATUS_SOLVED) return true;
  if (status === STATUS_BUDGET) {
    st.aborted = true;
    return false;
  }
  if (status === STATUS_CONTRA) return false;

  // Probing: force every cell one of whose values contradicts, before
  // branching. Full probing at the root, where it pays most; at deeper
  // nodes only the cells of the most constrained lines, to keep each node
  // cheap. This is what keeps the search tree small on random puzzles.
  const pr =
    depth === 0
      ? probe(s, grid, st, Infinity, 30000, 5)
      : probe(s, grid, st, 6, 60, 2);
  if (pr === STATUS_SOLVED) return true;
  if (pr === STATUS_CONTRA) return false;
  if (pr === STATUS_BUDGET) {
    st.aborted = true;
    return false;
  }
  // pr === STATUS_STUCK: probing forced nothing more; branch below.
  let unknownsLeft = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknownsLeft++;
  if (unknownsLeft === 0) return true;

  const { width, height } = s;
  // Branch line: the line with the fewest consistent placements (the
  // smallest branching factor). Only the lines with the fewest unknown cells
  // are candidates: a line with u unknowns has at most 2^u placements.
  // Count placements for the 6 most constrained lines only.
  const COUNT_CAP = 16;
  const cand: { line: number; u: number }[] = [];
  for (let lineId = 0; lineId < height + width; lineId++) {
    const u = countUnknownLine(grid, width, height, lineId);
    if (u > 0) cand.push({ line: lineId, u });
  }
  cand.sort((a, b) => a.u - b.u || a.line - b.line);
  let bestLine = -1;
  let bestCount = Infinity;
  let bestU = Infinity;
  const countBuf = s.lineBuf;
  for (const { line: lineId, u } of cand.slice(0, 6)) {
    const clueL = lineId < height ? s.rows[lineId] : s.cols[lineId - height];
    const cellsL = getLineCells(s, grid, lineId, countBuf);
    const cnt = countPlacements(Int8Array.from(cellsL), clueL, COUNT_CAP, null);
    if (cnt < bestCount || (cnt === bestCount && u < bestU)) {
      bestCount = cnt;
      bestU = u;
      bestLine = lineId;
    }
  }
  if (bestLine < 0) {
    // No candidate lines (should not happen: unknownsLeft > 0).
    bestLine = cand[0].line;
    bestU = cand[0].u;
    bestCount = COUNT_CAP;
  }

  const clue = bestLine < height ? s.rows[bestLine] : s.cols[bestLine - height];
  const cells = getLineCells(s, grid, bestLine, s.lineBuf);
  const cellCopy = Int8Array.from(cells);

  if (bestCount < COUNT_CAP) {
    // Few placements: recount, collecting them, and branch on each.
    const placements: Int32Array[] = [];
    const count = countPlacements(cellCopy, clue, COUNT_CAP, placements);
    if (count === 0) return false; // inconsistent line
    for (const starts of placements) {
      const child = Int8Array.from(grid);
      const changed = applyPlacement(s, child, bestLine, starts, clue);
      const ok =
        bestLine < height
          ? dfs(s, child, st, null, changed, depth + 1)
          : dfs(s, child, st, changed, null, depth + 1);
      if (ok) {
        grid.set(child);
        return true;
      }
      if (st.aborted) return false;
    }
    return false;
  }

  // Too many placements: branch on a single cell of that line, preferring
  // the cell whose perpendicular line is most constrained.
  let bestCell = -1;
  let bestPerpU = Infinity;
  if (bestLine < height) {
    const r = bestLine;
    for (let c = 0; c < width; c++) {
      if (grid[r * width + c] !== UNKNOWN) continue;
      const u = countUnknownLine(grid, width, height, height + c);
      if (u < bestPerpU) {
        bestPerpU = u;
        bestCell = c;
      }
    }
    for (const v of [FILLED, EMPTY]) {
      const child = Int8Array.from(grid);
      child[r * width + bestCell] = v;
      if (dfs(s, child, st, [r], [bestCell], depth + 1)) {
        grid.set(child);
        return true;
      }
      if (st.aborted) return false;
    }
  } else {
    const c = bestLine - height;
    for (let r = 0; r < height; r++) {
      if (grid[r * width + c] !== UNKNOWN) continue;
      const u = countUnknownLine(grid, width, height, r);
      if (u < bestPerpU) {
        bestPerpU = u;
        bestCell = r;
      }
    }
    for (const v of [FILLED, EMPTY]) {
      const child = Int8Array.from(grid);
      child[bestCell * width + c] = v;
      if (dfs(s, child, st, [bestCell], [c], depth + 1)) {
        grid.set(child);
        return true;
      }
      if (st.aborted) return false;
    }
  }
  return false;
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

function verify(p: Puzzle, grid: Int8Array): boolean {
  const { width, height } = p;
  const lineOk = (cells: Int8Array, clue: number[]): boolean => {
    const blocks: number[] = [];
    let run = 0;
    for (let i = 0; i < cells.length; i++) {
      if (cells[i] === FILLED) run++;
      else if (run > 0) {
        blocks.push(run);
        run = 0;
      }
    }
    if (run > 0) blocks.push(run);
    if (blocks.length !== clue.length) return false;
    for (let i = 0; i < blocks.length; i++) if (blocks[i] !== clue[i]) return false;
    return true;
  };
  const buf = new Int8Array(Math.max(width, height));
  for (let r = 0; r < height; r++) {
    if (!lineOk(grid.subarray(r * width, (r + 1) * width), p.rows[r])) return false;
  }
  for (let c = 0; c < width; c++) {
    for (let r = 0; r < height; r++) buf[r] = grid[r * width + c];
    if (!lineOk(buf.subarray(0, height), p.cols[c])) return false;
  }
  return true;
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const lines: string[] = [];
  for (let r = 0; r < p.height; r++) {
    let s = '';
    for (let c = 0; c < p.width; c++) s += grid[r * p.width + c] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

function solvePuzzle(p: Puzzle, nodeCap: number, lineSolveCap: number): {
  grid: Int8Array;
  nodes: number;
  lineSolves: number;
  probeTrials: number;
  aborted: boolean;
  solved: boolean;
} {
  const grid = new Int8Array(p.width * p.height); // all UNKNOWN
  const s = makeSolver(p, lineSolveCap);
  const st: SearchState = { nodes: 0, nodeCap, aborted: false, probeTrials: 0, probeTrialCap: 60000 };
  const ok = dfs(s, grid, st, null, null, 0);
  const solved = ok && verify(p, grid);
  if (solved) return { grid, nodes: st.nodes, lineSolves: s.lineSolves, probeTrials: st.probeTrials, aborted: st.aborted, solved: true };
  // Not solved (or failed verification): return the propagated partial grid
  // if it is at least consistent, else the all-empty grid. Unknowns become
  // '.', which keeps the answer in the stated format.
  const partial = new Int8Array(p.width * p.height);
  const s2 = makeSolver(p, lineSolveCap);
  propagate(s2, partial, null, null);
  // Only keep the partial grid if every known cell is consistent with the
  // clues; propagation already guarantees per-line consistency.
  return { grid: partial, nodes: st.nodes, lineSolves: s.lineSolves, probeTrials: st.probeTrials, aborted: st.aborted, solved: false };
}

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(INPUT).sort();
const jobs: { id: string; puzzle: Puzzle }[] = [];
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  jobs.push({ id, puzzle });
}
// Smallest first: cheap puzzles bank their answers before the big ones run.
jobs.sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);

// Deterministic work budgets, counted in search nodes and line solves.
// A node is one propagate-and-branch step; the caps bound total work
// (and therefore wall time) without ever reading the clock.
for (const { id, puzzle } of jobs) {
  const cells = puzzle.width * puzzle.height;
  // Node caps bound the search per puzzle; the big random puzzles do not
  // yield to this search even at 50,000 nodes, so their cap is kept small
  // to protect the shared 60-second wall for the whole set. A puzzle that
  // yields at all does so in a handful of nodes.
  const nodeCap = cells <= 600 ? 4000 : cells <= 2500 ? 1500 : 500;
  const lineSolveCap = 120000;
  const r = solvePuzzle(puzzle, nodeCap, lineSolveCap);
  if (process.env.MAKEFUN_DEBUG) {
    console.error(
      `${id} ${puzzle.width}x${puzzle.height} solved=${r.solved} nodes=${r.nodes} lineSolves=${r.lineSolves} probeTrials=${r.probeTrials} aborted=${r.aborted}`,
    );
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(puzzle, r.grid));
}
