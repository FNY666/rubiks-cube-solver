// The two-phase solver: Herbert Kociemba's algorithm.
//
// The first phase solves the cube's orientations and brings the four equatorial edges (the edges of the middle
// layer, BL, FL, BR and FR) home, using all eighteen moves.  The second phase places the rest of the pieces with
// the ten moves U, U2, U', R2, F2, D, D2, D', L2 and B2, which never change a piece's orientation and keep the
// equatorial edges among their own four positions.
//
// Both phases are pruned by tables that hold, for every state of the phase's own coordinates, the number of moves
// still needed; a branch that cannot be finished is cut at once.
//
// The tables are built at run time by a breadth-first search, so the repository ships no tables and the program
// answers the same cubes the same way on every run.  The search counts the states it visits and never reads a
// clock: the work it does is a function of the cubes it is given, not of the machine's speed.

import { CORNER_MOVE, CORNER_FLIP, EDGE_MOVE, EDGE_FLIP, type CubieState } from './cube.ts';

// ---------------------------------------------------------------- the moves

/** The 18 moves: face * 3 + power, a power of 0 a quarter turn, 1 a half turn, 2 a counter-clockwise quarter turn. */
const MOVES = 18;

/**
 * The moves of the second phase: U, U2, U', R2, F2, D, D2, D', L2 and B2.
 *
 * These are the moves that leave every piece's orientation alone and keep the equatorial edges among their own
 * four positions, so the second phase never has to turn a piece or to move an equatorial edge out of the frame.
 */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];

/**
 * The moves that may follow a move of the face `last`: no face twice running, and opposite faces only in the
 * order U D, R L, F B.  The last row is for the start of a solution, where every move is allowed.
 */
const NEXT1: number[][] = [];
const NEXT2: number[][] = [];
{
  for (let last = 0; last < 7; last++) {
    const a: number[] = [], b: number[] = [];
    for (let m = 0; m < MOVES; m++) {
      const face = (m / 3) | 0;
      if (last !== 6 && (face === last || face === last - 3)) continue;
      a.push(m);
    }
    for (const m of MOVES2) {
      const face = (m / 3) | 0;
      if (last !== 6 && (face === last || face === last - 3)) continue;
      b.push(m);
    }
    NEXT1.push(a); NEXT2.push(b);
  }
}

// ---------------------------------------------------------------- the pieces

/**
 * The equatorial edges: the four of the middle layer, BL, FL, BR and FR.
 *
 * They are the pieces the second phase cannot move out of the frame: the ten moves of the second phase keep them
 * among their own four positions, so the first phase has to bring them home and the second phase only has to
 * order them.
 */
const EQUATOR = [4, 5, 6, 7];
/**
 * The other eight edges: the ones of the U and D layers, DL, UL, DR, UR, DB, DF, UB and UF.
 *
 * They fill the eight positions the equatorial edges do not, so in the second phase their permutation among those
 * eight positions says where they are.
 */
const FRAME = [0, 1, 2, 3, 8, 9, 10, 11];

// The sizes of the coordinates.
const N_TWIST = 2187;   // the seven corner orientations, base three
const N_FLIP = 2048;    // the eleven edge orientations, base two
const N_SLICE = 495;    // the four equatorial positions, among the twelve
const N_ORD = 24;       // the order of the equatorial edges among those positions
const N_PERM8 = 40320;  // the permutations of eight pieces

// ---------------------------------------------------------------- the ranks

/**
 * The rank of a tuple of k distinct positions of n, in lexicographic order.
 *
 * The rank is the number of tuples that come before it, which the usual counting of the free positions gives.
 */
function tupleRank(pos: number[], k: number, n: number): number {
  let rank = 0;
  let used = 0;
  for (let i = 0; i < k; i++) {
    const p = pos[i];
    // The values below p that are not taken yet.
    let free = p;
    let mask = used & ((1 << p) - 1);
    while (mask) { mask &= mask - 1; free--; }
    // The number of tuples that follow this one at this slot.
    let ways = 1;
    for (let j = 1; j <= k - i - 1; j++) ways *= n - i - j;
    rank += free * ways;
    used |= 1 << p;
  }
  return rank;
}

/**
 * The rank of a sorted tuple of four positions of twelve among the sorted tuples.
 *
 * The ranks are counted by enumerating the sorted tuples in order, so the rank of a tuple is its place in that
 * order.  The table is built once, when the tables are built.
 */
const setRankTable = new Int32Array(1 << 16);

function setRank(sorted: number[]): number {
  let packed = 0;
  for (let i = 0; i < 4; i++) packed = (packed << 4) | sorted[i];
  return setRankTable[packed];
}

/** The sorted four positions of a set, by its rank. */
function unrankSet(rank: number): number[] {
  for (let packed = 0; packed < 1 << 16; packed++) {
    if (setRankTable[packed] !== rank) continue;
    return [(packed >> 12) & 15, (packed >> 8) & 15, (packed >> 4) & 15, packed & 15];
  }
  throw new Error('no set of that rank');
}

/** The rank of a permutation of four among the permutations of four, in lexicographic order. */
const permRankTable = new Int32Array(256);

function permRank(perm: number[]): number {
  let packed = 0;
  for (let i = 0; i < 4; i++) packed = (packed << 2) | perm[i];
  return permRankTable[packed];
}

/** The permutation of four, by its rank. */
function unrankPerm(rank: number): number[] {
  for (let packed = 0; packed < 256; packed++) {
    if (permRankTable[packed] !== rank) continue;
    return [(packed >> 6) & 3, (packed >> 4) & 3, (packed >> 2) & 3, packed & 3];
  }
  throw new Error('no permutation of that rank');
}

/** The tuple of k distinct positions of n, by its rank. */
function unrankTuple(rank: number, k: number, n: number): number[] {
  const out: number[] = [];
  const used = new Uint8Array(n);
  let r = rank;
  for (let i = 0; i < k; i++) {
    let ways = 1;
    for (let j = 1; j <= k - i - 1; j++) ways *= n - i - j;
    const digit = Math.floor(r / ways);
    r -= digit * ways;
    let seen = 0, v = 0;
    for (; v < n; v++) {
      if (used[v]) continue;
      if (seen === digit) break;
      seen++;
    }
    out.push(v);
    used[v] = 1;
  }
  return out;
}

// ---------------------------------------------------------------- the tables

interface Tables {
  // The move tables, one row of eighteen moves per state.
  twistMv: Int32Array;
  flipMv: Int32Array;
  sliceMv: Int32Array;
  ordMv: Int32Array;
  cpMv: Int32Array;
  feMv: Int32Array;
  // The pruning tables: the number of moves still needed.
  pTwist: Uint8Array;
  pFlip: Uint8Array;
  pCorner: Uint8Array;
  pEdge: Uint8Array;
}

let T: Tables | null = null;

/** The state after a move, as a fresh object. */
function apply(st: CubieState, m: number): CubieState {
  const cm = CORNER_MOVE[m], cf = CORNER_FLIP[m], em = EDGE_MOVE[m], ef = EDGE_FLIP[m];
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let p = 0; p < 8; p++) { cp[cm[p]] = st.cp[p]; co[cm[p]] = (st.co[p] + cf[p]) % 3; }
  for (let p = 0; p < 12; p++) { ep[em[p]] = st.ep[p]; eo[em[p]] = (st.eo[p] + ef[p]) % 2; }
  return { cp, co, ep, eo };
}

/**
 * A cube with the given pieces at the given positions, the other pieces filling the positions left over.
 *
 * The probe has to be a cube that can really occur: every piece once.  Moving a piece without taking it from
 * where it was would leave two positions holding the same piece, and the coordinates of such a cube are
 * meaningless.
 */
function probeEdges(pieces: number[], pos: number[]): CubieState {
  const cp = Int8Array.from({ length: 8 }, (_, i) => i);
  const ep = Int8Array.from({ length: 12 }, (_, i) => i);
  const taken = new Uint8Array(12), used = new Uint8Array(12);
  for (let i = 0; i < pos.length; i++) {
    ep[pos[i]] = pieces[i];
    taken[pos[i]] = 1;
    used[pieces[i]] = 1;
  }
  let k = 0;
  for (let p = 0; p < 12; p++) {
    if (taken[p]) continue;
    while (used[k]) k++;
    ep[p] = k;
    used[k] = 1;
  }
  return { cp, co: new Int8Array(8), ep, eo: new Int8Array(12) };
}

/** The twist of a cube. */
function twistOf(st: CubieState): number {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + st.co[i];
  return v;
}

/** The flip of a cube. */
function flipOf(st: CubieState): number {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + st.eo[i];
  return v;
}

/** The set of the equatorial edges' positions, as a rank among the sorted four-tuples. */
function sliceOf(st: CubieState): number {
  const pos: number[] = [];
  for (let p = 0; p < 12; p++) if (EQUATOR.includes(st.ep[p])) pos.push(p);
  pos.sort((a, b) => a - b);
  return setRank(pos);
}

/**
 * The order of the equatorial edges among their positions, as a rank among the permutations of four.
 *
 * The order is the tuple of the places of the four equatorial edges among their sorted set of positions.  It
 * only means anything when the set is the equatorial one, which is the case throughout the second phase.
 */
function ordOf(st: CubieState): number {
  const pos: number[] = [];
  for (const piece of EQUATOR) {
    for (let p = 0; p < 12; p++) if (st.ep[p] === piece) { pos.push(p); break; }
  }
  const sorted = pos.slice().sort((a, b) => a - b);
  return permRank(pos.map((p) => sorted.indexOf(p)));
}

/** The corners' permutation, as a rank among the permutations of eight. */
function cpOf(st: CubieState): number {
  const pos: number[] = [];
  for (let p = 0; p < 8; p++) pos.push(st.cp[p]);
  return tupleRank(pos, 8, 8);
}

/**
 * The frame edges' permutation, as a rank among the permutations of eight.
 *
 * The frame edges are the eight edges that are not equatorial; in the second phase they fill the eight positions
 * the equatorial edges do not, so their permutation among those positions says where they are.
 */
function feOf(st: CubieState): number {
  const index: number[] = [];
  for (const piece of FRAME) {
    let p = 0;
    for (let q = 0; q < 12; q++) if (st.ep[q] === piece) { p = q; break; }
    index.push(FRAME.indexOf(p));
  }
  return tupleRank(index, 8, 8);
}

/** Builds the rank tables. */
function buildRankTables(): void {
  setRankTable.fill(-1);
  permRankTable.fill(-1);
  {
    let rank = 0;
    for (let a = 0; a < 12; a++)
      for (let b = a + 1; b < 12; b++)
        for (let c = b + 1; c < 12; c++)
          for (let d = c + 1; d < 12; d++) {
            const packed = (a << 12) | (b << 8) | (c << 4) | d;
            setRankTable[packed] = rank++;
          }
  }
  {
    let rank = 0;
    for (let a = 0; a < 4; a++)
      for (let b = 0; b < 4; b++) {
        if (b === a) continue;
        for (let c = 0; c < 4; c++) {
          if (c === a || c === b) continue;
          for (let d = 0; d < 4; d++) {
            if (d === a || d === b || d === c) continue;
            const packed = (a << 6) | (b << 4) | (c << 2) | d;
            permRankTable[packed] = rank++;
          }
        }
      }
  }
}

/** Builds every table. */
export function buildTables(): Tables {
  if (T !== null) return T;
  buildRankTables();

  const btwistMv = new Int32Array(N_TWIST * MOVES);
  const bflipMv = new Int32Array(N_FLIP * MOVES);
  const bsliceMv = new Int32Array(N_SLICE * MOVES);
  const bordMv = new Int32Array(N_ORD * MOVES);
  const bcpMv = new Int32Array(N_PERM8 * MOVES);
  const bfeMv = new Int32Array(N_PERM8 * MOVES);

  // The twist's move table.
  for (let t = 0; t < N_TWIST; t++) {
    const st = {
      cp: Int8Array.from({ length: 8 }, (_, i) => i), co: new Int8Array(8),
      ep: Int8Array.from({ length: 12 }, (_, i) => i), eo: new Int8Array(12),
    };
    let v = t;
    for (let i = 6; i >= 0; i--) { st.co[i] = v % 3; v = (v / 3) | 0; }
    // The eighth corner's orientation follows: the eight sum to a multiple of three.
    let sum = 0;
    for (let i = 0; i < 7; i++) sum += st.co[i];
    st.co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < MOVES; m++) btwistMv[t * MOVES + m] = twistOf(apply(st, m));
  }

  // The flip's move table.
  for (let f = 0; f < N_FLIP; f++) {
    const st = {
      cp: Int8Array.from({ length: 8 }, (_, i) => i), co: new Int8Array(8),
      ep: Int8Array.from({ length: 12 }, (_, i) => i), eo: new Int8Array(12),
    };
    let v = f;
    for (let i = 10; i >= 0; i--) { st.eo[i] = v & 1; v = (v / 2) | 0; }
    // The twelfth edge's orientation follows: the twelve sum to an even number.
    let sum = 0;
    for (let i = 0; i < 11; i++) sum += st.eo[i];
    st.eo[11] = sum % 2;
    for (let m = 0; m < MOVES; m++) bflipMv[f * MOVES + m] = flipOf(apply(st, m));
  }

  // The equatorial edges' set of positions.
  for (let s = 0; s < N_SLICE; s++) {
    const sorted = unrankSet(s);
    const st = probeEdges(EQUATOR.slice(), sorted);
    for (let m = 0; m < MOVES; m++) bsliceMv[s * MOVES + m] = sliceOf(apply(st, m));
  }

  // The equatorial edges' order among their positions.  Only the moves of the second phase are of use, since
  // they are the only ones that keep the equatorial edges among their own positions.
  for (let o = 0; o < N_ORD; o++) {
    const perm = unrankPerm(o);
    // The order is the tuple of the places of the four pieces among the four positions, so the piece EQUATOR[i]
    // sits at the position EQUATOR[perm[i]].
    const pos = perm.map((p) => EQUATOR[p]);
    const st = probeEdges(EQUATOR.slice(), pos);
    for (let m = 0; m < MOVES; m++) bordMv[o * MOVES + m] = ordOf(apply(st, m));
  }

  // The corners' permutation.
  for (let c = 0; c < N_PERM8; c++) {
    const pieces = unrankTuple(c, 8, 8);
    const st = {
      cp: Int8Array.from(pieces), co: new Int8Array(8),
      ep: Int8Array.from({ length: 12 }, (_, i) => i), eo: new Int8Array(12),
    };
    for (let m = 0; m < MOVES; m++) bcpMv[c * MOVES + m] = cpOf(apply(st, m));
  }

  // The frame edges' permutation.
  for (let e = 0; e < N_PERM8; e++) {
    const index = unrankTuple(e, 8, 8);
    // The frame piece i sits at the frame position of the i-th entry of the tuple.
    const pos = index.map((j) => FRAME[j]);
    const st = {
      cp: Int8Array.from({ length: 8 }, (_, i) => i), co: new Int8Array(8),
      ep: Int8Array.from({ length: 12 }, (_, i) => i), eo: new Int8Array(12),
    };
    const taken = new Uint8Array(12), used = new Uint8Array(12);
    for (let i = 0; i < 8; i++) {
      st.ep[pos[i]] = FRAME[i];
      taken[pos[i]] = 1;
      used[FRAME[i]] = 1;
    }
    let k = 0;
    for (let p = 0; p < 12; p++) {
      if (taken[p]) continue;
      while (used[k]) k++;
      st.ep[p] = k;
      used[k] = 1;
    }
    for (let m = 0; m < MOVES; m++) bfeMv[e * MOVES + m] = feOf(apply(st, m));
  }

  // The pruning tables.
  const bpTwist = new Uint8Array(N_TWIST * N_SLICE).fill(255);
  const bpFlip = new Uint8Array(N_FLIP * N_SLICE).fill(255);
  // The second phase's tables hold the order of the equatorial edges together with the permutation of the corners
  // and with the permutation of the frame edges: the order is a coordinate of its own, of twenty-four states, and
  // the second phase's moves keep the equatorial edges among their own positions.
  const bpCorner = new Uint8Array(N_ORD * N_PERM8).fill(255);
  const bpEdge = new Uint8Array(N_ORD * N_PERM8).fill(255);

  {
    // The goal of the first phase: the twist zero, the flip zero and the equatorial edges home.
    const home = setRank(EQUATOR.slice());
    const queue = new Int32Array(N_TWIST * N_SLICE);
    let head = 0, tail = 0;
    bpTwist[home] = 0; queue[tail++] = home;
    while (head < tail) {
      const s = queue[head++];
      const t = (s / N_SLICE) | 0, sl = s % N_SLICE;
      const d = bpTwist[s] + 1;
      for (let m = 0; m < MOVES; m++) {
        const x = btwistMv[t * MOVES + m] * N_SLICE + bsliceMv[sl * MOVES + m];
        if (bpTwist[x] === 255) { bpTwist[x] = d; queue[tail++] = x; }
      }
    }
  }
  {
    const home = setRank(EQUATOR.slice());
    const queue = new Int32Array(N_FLIP * N_SLICE);
    let head = 0, tail = 0;
    bpFlip[home] = 0; queue[tail++] = home;
    while (head < tail) {
      const s = queue[head++];
      const f = (s / N_SLICE) | 0, sl = s % N_SLICE;
      const d = bpFlip[s] + 1;
      for (let m = 0; m < MOVES; m++) {
        const x = bflipMv[f * MOVES + m] * N_SLICE + bsliceMv[sl * MOVES + m];
        if (bpFlip[x] === 255) { bpFlip[x] = d; queue[tail++] = x; }
      }
    }
  }
  {
    // The goal of the second phase: the equatorial edges home and in order, the corners home and the frame edges
    // home.  The BFS runs over the order and the permutation together, since the second phase's moves change both
    // at once.
    const queue = new Int32Array(N_ORD * N_PERM8);
    let head = 0, tail = 0;
    bpCorner[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const s = queue[head++];
      const ord = (s / N_PERM8) | 0, c = s % N_PERM8;
      const d = bpCorner[s] + 1;
      for (const m of MOVES2) {
        const x = bordMv[ord * MOVES + m] * N_PERM8 + bcpMv[c * MOVES + m];
        if (bpCorner[x] === 255) { bpCorner[x] = d; queue[tail++] = x; }
      }
    }
    const queue2 = new Int32Array(N_ORD * N_PERM8);
    head = 0; tail = 0;
    bpEdge[0] = 0; queue2[tail++] = 0;
    while (head < tail) {
      const s = queue2[head++];
      const ord = (s / N_PERM8) | 0, e = s % N_PERM8;
      const d = bpEdge[s] + 1;
      for (const m of MOVES2) {
        const x = bordMv[ord * MOVES + m] * N_PERM8 + bfeMv[e * MOVES + m];
        if (bpEdge[x] === 255) { bpEdge[x] = d; queue2[tail++] = x; }
      }
    }
  }

  T = { btwistMv, bflipMv, bsliceMv, bordMv, bcpMv, bfeMv, bpTwist, bpFlip, bpCorner, bpEdge };
  pTwist = bpTwist; pFlip = bpFlip; pCorner = bpCorner; pEdge = bpEdge;
  twistMv = btwistMv; flipMv = bflipMv; sliceMv = bsliceMv;
  ordMv = bordMv; cpMv = bcpMv; feMv = bfeMv;
  return T;
}

// ---------------------------------------------------------------- the search

// The frames of the searches: the state of each level of the stack.  The two searches have their own frames,
// since the second phase runs inside the first.
const p2Ord = new Int32Array(64), p2Cp = new Int32Array(64), p2Fe = new Int32Array(64);
const p2Left = new Int8Array(64), p2Last = new Int8Array(64), p2Next = new Int8Array(64);
const p1Twist = new Int32Array(64), p1Flip = new Int32Array(64), p1Slice = new Int32Array(64);
const p1Left = new Int8Array(64), p1Last = new Int8Array(64), p1Next = new Int8Array(64);

/** The path of the solution being looked for. */
const path = new Int8Array(64);
/** The path of the second phase, which is written after the first phase's moves. */
const path2 = new Int8Array(64);
let path2Len = 0;

/** The number of states the search visited, and the limit on it. */
let visited = 0;
let nodeLimit = Infinity;
/** Whether the search should stop: 0 to carry on, 1 when the budget is spent. */
let stopSearch = 0;

/** The best solution found so far, and its length. */
let bestPath = new Int8Array(64);
let bestLen = 0;

/** The cube being solved, and the tables. */
let startCube: CubieState;
let tab: Tables;

// The tables the searches read, kept at the top level so that the hot loops read a plain variable.
var pTwist: Uint8Array, pFlip: Uint8Array, pCorner: Uint8Array, pEdge: Uint8Array;
var twistMv: Int32Array, flipMv: Int32Array, sliceMv: Int32Array;
var ordMv: Int32Array, cpMv: Int32Array, feMv: Int32Array;

/** The lower bound on the moves the first phase still needs. */
function bound1(twist: number, flip: number, slice: number): number {
  const a = pTwist[twist * N_SLICE + slice];
  const b = pFlip[flip * N_SLICE + slice];
  return a > b ? a : b;
}

/** The lower bound on the moves the second phase still needs. */
function bound2(ord: number, cp: number, fe: number): number {
  const a = pCorner[ord * N_PERM8 + cp];
  const b = pEdge[ord * N_PERM8 + fe];
  return a > b ? a : b;
}

/**
 * The second phase's search: the moves that lead to the solved cube in `left` moves, or fewer.
 *
 * Answers 1 when it finds one.  The bound is the pruning tables' distances, which are lower bounds on the moves
 * still needed, so a branch that cannot be finished is cut at once.  The bound is zero exactly when the cube is
 * solved, so the tables tell the search when it has arrived.
 *
 * The search keeps its own stack rather than recursing, so that a deep branch cannot overflow the stack.
 */
function phase2(ord: number, cp: number, fe: number, left: number, last: number): boolean {
  const fOrd = p2Ord, fCp = p2Cp, fFe = p2Fe, fLeft = p2Left, fLast = p2Last, fNext = p2Next;
  let depth = 0;
  fOrd[0] = ord; fCp[0] = cp; fFe[0] = fe; fLeft[0] = left; fLast[0] = last; fNext[0] = 0;

  for (;;) {
    visited++;
    const o = fOrd[depth], c = fCp[depth], e = fFe[depth], l = fLeft[depth], lt = fLast[depth];
    const b = bound2(o, c, e);
    if (b === 0) {
      // The cube is solved: the solution is the moves of the path.
      path2Len = depth;
      return true;
    }
    const next = NEXT2[lt];
    let i = fNext[depth];
    let moved = false;
    while (i < next.length) {
      const m = next[i];
      i++;
      const no = ordMv[o * MOVES + m], nc = cpMv[c * MOVES + m], ne = feMv[e * MOVES + m];
      if (bound2(no, nc, ne) <= l - 1) {
        fNext[depth] = i;
        path2[depth] = m;
        depth++;
        fOrd[depth] = no; fCp[depth] = nc; fFe[depth] = ne; fLeft[depth] = l - 1; fLast[depth] = (m / 3) | 0; fNext[depth] = 0;
        moved = true;
        break;
      }
    }
    if (moved) {
      if (visited > nodeLimit) { stopSearch = 1; return false; }
      continue;
    }
    fNext[depth] = i;
    // No move left at this level: backtrack.
    depth--;
    if (depth < 0) return false;
    if (visited > nodeLimit) { stopSearch = 1; return false; }
  }
}

/**
 * The first phase's search: the moves that lead to a state the second phase can finish.
 *
 * The first phase's goal is the twist zero, the flip zero and the equatorial edges home, which is where the
 * pruning table's distance is zero.  The search looks for a first phase of at most `d1` moves, and at every
 * goal it starts the second phase with the moves that are left of the total.
 *
 * The search keeps its own stack rather than recursing, so that a deep branch cannot overflow the stack.
 */
function phase1(twist: number, flip: number, slice: number, left: number, last: number, d1: number): void {
  const fTwist = p1Twist, fFlip = p1Flip, fSlice = p1Slice, fLeft = p1Left, fLast = p1Last, fNext = p1Next;
  let depth = 0;
  fTwist[0] = twist; fFlip[0] = flip; fSlice[0] = slice; fLeft[0] = left; fLast[0] = last; fNext[0] = 0;

  for (;;) {
    visited++;
    const t = fTwist[depth], f = fFlip[depth], sl = fSlice[depth], l = fLeft[depth], lt = fLast[depth];
    const b = bound1(t, f, sl);
    if (l === 0) {
      // The first phase has used its moves: the goal is reached when the bound is zero.
      if (b === 0) {
        // The goal of the first phase.  The second phase may only be started when the last move of the first
        // phase is not one of the second phase's moves: those moves keep the orientations and the equatorial
        // edges where they are, so a first phase that ended with one of them had already reached its goal a
        // move earlier, and the second phase was started from there with at least as much room.
        if (d1 === 0 || !MOVES2.includes(path[d1 - 1])) {
          // The cube the first phase reached: the cube of the start with the moves of the path applied.
          let cube = startCube;
          for (let i = 0; i < d1; i++) cube = apply(cube, path[i]);
          const lastFace = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
          const ord = ordOf(cube), cp = cpOf(cube), fe = feOf(cube);
          const b2 = bound2(ord, cp, fe);
          for (let d2 = b2; d1 + d2 < bestLen; d2++) {
            if (phase2(ord, cp, fe, d2, lastFace)) {
              bestLen = d1 + path2Len;
              bestPath = Int8Array.from(Array.from(path.slice(0, d1)).concat(Array.from(path2.slice(0, path2Len))));
              break;
            }
            if (stopSearch) return;
          }
        }
      }
      // Backtrack.
      depth--;
      if (depth < 0) return;
      if (stopSearch) return;
      if (visited > nodeLimit) { stopSearch = 1; return; }
      continue;
    }
    const next = NEXT1[lt];
    let i = fNext[depth];
    let moved = false;
    while (i < next.length) {
      const m = next[i];
      i++;
      const nt = twistMv[t * MOVES + m], nf = flipMv[f * MOVES + m], ns = sliceMv[sl * MOVES + m];
      if (bound1(nt, nf, ns) <= l - 1) {
        fNext[depth] = i;
        path[depth] = m;
        depth++;
        fTwist[depth] = nt; fFlip[depth] = nf; fSlice[depth] = ns; fLeft[depth] = l - 1;
        fLast[depth] = (m / 3) | 0; fNext[depth] = 0;
        moved = true;
        break;
      }
    }
    if (moved) {
      if (visited > nodeLimit) { stopSearch = 1; return; }
      continue;
    }
    fNext[depth] = i;
    // No move left at this level: backtrack.
    depth--;
    if (depth < 0) return;
    if (visited > nodeLimit) { stopSearch = 1; return; }
  }
}

/**
 * Searches a cube for a short solution.
 *
 * The search looks for the shortest solution it can within `limit` visited states and `maxLength` moves.
 *
 * The search is over the length of the whole solution.  For a solution of `len` moves the first phase may use
 * any number of them and the second phase the rest, so the first phase's search is run for every split the
 * pruning bound allows, from the shortest first phase to one that leaves a single move to the second phase.
 *
 * The first phase's bound does not know what the second phase will need, so the deepest searches are the
 * expensive ones and they are the last to run: a search for a longer solution reuses nothing of the searches
 * before it.  The search therefore keeps the best solution it has found and stops as soon as the budget is
 * spent.
 */
export function solve(cube: CubieState, maxLength: number, limit: number): Int8Array | null {
  tab = buildTables();
  startCube = cube;
  visited = 0;
  nodeLimit = limit;
  stopSearch = 0;
  bestLen = maxLength + 1;
  bestPath = new Int8Array(64);

  const twist = twistOf(cube), flip = flipOf(cube), slice = sliceOf(cube);

  // The shortest first phase the bound allows, and the shortest whole solution: the first phase's moves and
  // at least one move of the second phase.
  const minD1 = bound1(twist, flip, slice);
  for (let len = minD1 + 1; len <= maxLength; len++) {
    // A first phase of `d1` moves leaves `len - d1` moves to the second phase, which needs at least one.
    for (let d1 = minD1; d1 < len; d1++) {
      // A solution of `len` moves is wanted, so a first phase that already leads to a longer one is of no use.
      if (d1 >= bestLen) break;
      phase1(twist, flip, slice, d1, 6, d1);
      if (stopSearch === 1) return bestLen <= maxLength ? bestPath : null;
      // The first phase's search found a solution of `len` moves or none.
      if (bestLen <= len) break;
    }
  }
  if (bestLen > maxLength) return null;
  return bestPath;
}

/** The number of states the last search visited. */
export function visitedCount(): number {
  return visited;
}
