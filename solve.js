// A fast line diff whose run(input) returns exactly makefun-diff 1.0.0's
// patch for { old, new }.
//
// The reference is Myers's greedy search over line tokens with the
// deletion preferred on ties, followed by the reference's patch
// formatting. This module runs the same search, but over integer line ids
// in typed arrays, with a per-depth trace instead of a linked list of
// path objects, so nothing is allocated inside the search loop.
//
// Lines: a text is cut after every "\n" (a "\r" is part of its line); a
// last line with no "\n" is a line too; two lines are equal only when
// they are the same code units, newline or its absence included.

const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function linesOf(text) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const lines = new Array(last + 1);
  let count = 0;
  for (let i = 0; i < last; i++) lines[count++] = parts[i] + '\n';
  if (parts[last] !== '') lines[count++] = parts[last];
  lines.length = count;
  return lines;
}

/** The runs of the edit script of A into B: [{ kind, count }], in order. */
function editRuns(A, B) {
  const N = A.length;
  const M = B.length;
  if (N === 0 && M === 0) return [];
  if (N === 0) return [{ kind: INSERT, count: M }];
  if (M === 0) return [{ kind: DELETE, count: N }];

  // trace[d] is an Int32Array of length 2*d+1; trace[d][k+d] is the old
  // lines consumed after the snake on diagonal k at depth d, plus one,
  // so 0 means no path of d edits reaches that diagonal (a fresh
  // Int32Array is already all zeros, so no fill is needed).
  const trace = [];
  let x = 0;
  let y = 0;
  while (x < N && y < M && A[x] === B[y]) {
    x++;
    y++;
  }
  trace.push(new Int32Array([x + 1]));
  let D = -1;
  if (x === N && y === M) {
    D = 0;
  } else {
    const maxD = N + M;
    outer: for (let d = 1; d <= maxD; d++) {
      const prev = trace[d - 1];
      const cur = new Int32Array(2 * d + 1);
      trace.push(cur);
      for (let k = -d, i = 0; k <= d; k += 2, i += 2) {
        // Deletion candidate from diagonal k-1 (prev index i-2):
        // it consumes old line v, so it needs v < N, and lands at v + 1.
        let xd = -1;
        if (i - 2 >= 0) {
          const v = prev[i - 2];
          if (v > 0 && v - 1 < N) xd = v;
        }
        // Insertion candidate from diagonal k+1 (prev index i):
        // it consumes new line v - 1 - k, so it needs v - 1 - k <= M,
        // and keeps the old count v - 1.
        let xi = -1;
        if (i < prev.length) {
          const v = prev[i];
          if (v > 0 && v - 1 - k <= M) xi = v - 1;
        }
        if (xd < 0 && xi < 0) continue;
        // The deletion wins when both reach the same point.
        x = xd >= 0 && (xi < 0 || xd >= xi) ? xd : xi;
        y = x - k;
        // The snake, four lines at a time, then one at a time.
        while (x + 4 <= N && y + 4 <= M && A[x] === B[y] && A[x + 1] === B[y + 1] && A[x + 2] === B[y + 2] && A[x + 3] === B[y + 3]) {
          x += 4;
          y += 4;
        }
        while (x < N && y < M && A[x] === B[y]) {
          x++;
          y++;
        }
        cur[i] = x + 1;
        if (x === N && y === M) {
          D = d;
          break outer;
        }
      }
    }
  }
  if (D < 0) throw new Error('diff: the search ended without reaching both ends');

  // Walk the trace back from (N, M), collecting runs in reverse.
  const rev = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else rev.push({ kind, count });
  };
  x = N;
  y = M;
  for (let d = D; d >= 1; d--) {
    const prev = trace[d - 1];
    const k = x - y;
    // The step into this diagonal, recomputed from depth d-1 the way
    // the forward search chose it.
    let xd = -1;
    let xi = -1;
    const id = (k - 1) + (d - 1);
    const ii = (k + 1) + (d - 1);
    if (id >= 0 && id < prev.length) {
      const v = prev[id];
      if (v > 0 && v - 1 < N) xd = v;
    }
    if (ii >= 0 && ii < prev.length) {
      const v = prev[ii];
      if (v > 0 && v - 1 - k <= M) xi = v - 1;
    }
    const byDeletion = xd >= 0 && (xi < 0 || xd >= xi);
    const xStep = byDeletion ? xd : xi;
    const yStep = xStep - k;
    // The snake back to the point right after the step.
    let keep = 0;
    while (x > xStep && y > yStep && A[x - 1] === B[y - 1]) {
      x--;
      y--;
      keep++;
    }
    push(KEEP, keep);
    if (byDeletion) {
      push(DELETE, 1);
      x = xStep - 1;
      y = yStep;
    } else {
      push(INSERT, 1);
      x = xStep;
      y = yStep - 1;
    }
  }
  // The opening snake from (0, 0).
  push(KEEP, x);
  rev.reverse();
  return rev;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** make.fun's own patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diff: the input is { old, new }, two strings');
  }
  const a = linesOf(input.old);
  const b = linesOf(input.new);
  const n = a.length;
  const m = b.length;

  // One id per distinct line, shared by both texts, so equal lines
  // compare as equal integers.
  const ids = new Map();
  const toIds = (lines) => {
    const out = new Int32Array(lines.length);
    for (let i = 0; i < lines.length; i++) {
      const s = lines[i];
      let id = ids.get(s);
      if (id === undefined) {
        id = ids.size;
        ids.set(s, id);
      }
      out[i] = id;
    }
    return out;
  };
  const A = toIds(a);
  const B = toIds(b);

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of editRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix))) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  if (suffix > 0) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === KEEP) last.count += suffix;
    else runs.push({ kind: KEEP, count: suffix });
  }

  // The change runs: each a stretch of deletions and insertions between
  // two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
