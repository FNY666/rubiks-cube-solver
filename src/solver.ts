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

import { CORNER_MOVE, CORNER_FLIP, EDGE_MOVE, EDGE_FLIP, ROTATIONS, rotateState, type CubieState } from './cube.ts';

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
/**
 * The moves that may follow a move of the face `last`: no face twice running, and opposite faces only in the
 * order U D, R L, F B.  The last row is for the start of a solution, where every move is allowed.
 *
 * The lists are held in flat arrays with the start of each list at its own place, so that the searches, which
 * read them at every node, read a plain typed array and not an array of arrays.
 */
const NEXT1: number[][] = [];
const NEXT2: number[][] = [];
{
  for (let last = 0; last < 7; last++) {
    const a: number[] = [], b: number[] = [];
    for (let m = 0; m < MOVES; m++) {
      const face = (m / 3) | 0;
      if (last !== 6 && face === last) continue;
      a.push(m);
    }
    for (const m of MOVES2) {
      const face = (m / 3) | 0;
      // The second phase's moves keep the cube's orientation and the equatorial edges where they are, and the
      // only rule that holds for them is that a face is not turned twice running.  Opposite faces are turned one
      // after the other freely here, since the second phase has only the ten moves that leave the equatorial
      // edges among their own positions, and both of a pair of opposite faces are among them.
      if (last !== 6 && face === last) continue;
      b.push(m);
    }
    NEXT1.push(a); NEXT2.push(b);
  }
}

/** The lists of the first phase's moves, flat: the list of a face starts at NEXT1_START[face]. */
const NEXT1_FLAT = new Int32Array(7 * MOVES);
const NEXT1_START = new Int32Array(8);
const NEXT1_LEN = new Int32Array(8);
{
  let at = 0;
  for (let last = 0; last < 7; last++) {
    NEXT1_START[last] = at;
    NEXT1_LEN[last] = NEXT1[last].length;
    for (const m of NEXT1[last]) NEXT1_FLAT[at++] = m;
  }
  NEXT1_START[7] = at;
}

/** The lists of the second phase's moves, flat. */
const NEXT2_FLAT = new Int32Array(7 * MOVES2.length);
const NEXT2_START = new Int32Array(8);
const NEXT2_LEN = new Int32Array(8);
{
  let at = 0;
  for (let last = 0; last < 7; last++) {
    NEXT2_START[last] = at;
    NEXT2_LEN[last] = NEXT2[last].length;
    for (const m of NEXT2[last]) NEXT2_FLAT[at++] = m;
  }
  NEXT2_START[7] = at;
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

/**
 * The lower bound on the length of any second phase.
 *
 * It is the smallest distance the second phase's pruning tables hold, apart from the goal's own zero, which is the
 * length of the shortest second phase there is.  A whole solution is a first phase and a second phase, so it is
 * at least this long, and the first phase's search uses that to know how deep it may go.  The tables set it when
 * they are built.
 */
let minPhase2 = 8;
/** The length of the shortest second phase there is, as the tables say it. */
let minPhase2Table = 8;

// The sizes of the coordinates.
const N_TWIST = 2187;   // the seven corner orientations, base three
const N_FLIP = 2048;    // the eleven edge orientations, base two
const N_SLICE = 495;    // the four equatorial positions, among the twelve
const N_ORD = 24;       // the order of the equatorial edges among those positions
const N_PERM8 = 40320;  // the permutations of eight pieces
const N_TF = N_TWIST * N_FLIP;  // the twist and the flip together
const N_TFS = N_TWIST * N_SLICE;  // the twist and the equatorial edges' set together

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

/**
 * The sorted four positions of a set, by its rank.
 *
 * The ranks are counted by enumerating the sorted tuples in order, so the tuple of a rank is found by enumerating
 * them again and picking the one of that rank.  The tuples are kept, so that the search for one is a lookup and
 * not a walk over all of them.
 */
const setByRank: number[][] = [];
function unrankSet(rank: number): number[] {
  const out = setByRank[rank];
  if (out === undefined) throw new Error('no set of that rank');
  return out;
}

/** The rank of a permutation of four among the permutations of four, in lexicographic order. */
const permRankTable = new Int32Array(256);

function permRank(perm: number[]): number {
  let packed = 0;
  for (let i = 0; i < 4; i++) packed = (packed << 2) | perm[i];
  return permRankTable[packed];
}

/** The permutation of four, by its rank. */
const permByRank: number[][] = [];
function unrankPerm(rank: number): number[] {
  const out = permByRank[rank];
  if (out === undefined) throw new Error('no permutation of that rank');
  return out;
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
  pTF: Uint8Array;
  pTS: Uint8Array;
  pFS: Uint8Array;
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

/**
 * The order of the equatorial edges among their positions, from the edges' positions.
 *
 * The order is the tuple of the places of the four equatorial edges among their sorted set of positions.  It
 * only means anything when the set is the equatorial one, which is the case at the goal of the first phase.
 */
function ordOfEdgesAt(ep: Int8Array | Uint8Array, base: number): number {
  const pos: number[] = [];
  for (const piece of EQUATOR) {
    for (let p = 0; p < 12; p++) if (ep[base + p] === piece) { pos.push(p); break; }
  }
  const sorted = pos.slice().sort((a, b) => a - b);
  return permRank(pos.map((p) => sorted.indexOf(p)));
}

/**
 * The frame edges' permutation, from the edges' positions.
 *
 * The frame edges are the eight edges that are not equatorial; in the second phase they fill the eight positions
 * the equatorial edges do not, so their permutation among those positions says where they are.
 */
function feOfEdgesAt(ep: Int8Array | Uint8Array, base: number): number {
  const index: number[] = [];
  for (const piece of FRAME) {
    let p = 0;
    for (let q = 0; q < 12; q++) if (ep[base + q] === piece) { p = q; break; }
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
            setRankTable[packed] = rank;
            setByRank.push([a, b, c, d]);
            rank++;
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
            permRankTable[packed] = rank;
            permByRank.push([a, b, c, d]);
            rank++;
          }
        }
      }
  }
}

/** Builds every table. */
export function buildTables(): Tables {
  if (T !== null) return T;
  let t0 = Date.now();
  buildRankTables();
  const mark = (name: string) => { if (process.env.TRACEB) console.error(name, Date.now() - t0); t0 = Date.now(); };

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

  mark('rank tables');
  mark('move tables');

  // The pruning tables.
  const bpTwist = new Uint8Array(N_TWIST * N_SLICE).fill(255);
  const bpFlip = new Uint8Array(N_FLIP * N_SLICE).fill(255);
  // The second phase's tables hold the order of the equatorial edges together with the permutation of the corners
  // and with the permutation of the frame edges: the order is a coordinate of its own, of twenty-four states, and
  // the second phase's moves keep the equatorial edges among their own positions.
  let bptf: Uint8Array, bpts: Uint8Array, bpfs: Uint8Array;
  const bpCorner = new Uint8Array(N_ORD * N_PERM8).fill(255);
  const bpEdge = new Uint8Array(N_ORD * N_PERM8).fill(255);

  {
    // The twist and the flip together: the two change under a move independently of one another, so they make a
    // coordinate of their own, and the distance of that coordinate is a far tighter bound than the two distances
    // taken one after the other.
    const bpTF = new Uint8Array(N_TF).fill(255);
    const queue = new Int32Array(N_TF);
    let head = 0, tail = 0;
    bpTF[0] = 0; queue[tail++] = 0;
    while (head < tail) {
      const s = queue[head++];
      const t = (s / N_FLIP) | 0, f = s % N_FLIP;
      const d = bpTF[s] + 1;
      for (let m = 0; m < MOVES; m++) {
        const x = btwistMv[t * MOVES + m] * N_FLIP + bflipMv[f * MOVES + m];
        if (bpTF[x] === 255) { bpTF[x] = d; queue[tail++] = x; }
      }
    }
    bptf = bpTF;
  }
  {
    // The twist and the equatorial edges' set of positions together, and the flip and that set together.  Each
    // of the two is a tighter bound than the distance of its own coordinate by itself.
    const bpTS = new Uint8Array(N_TFS).fill(255);
    const queue = new Int32Array(N_TFS);
    let head = 0, tail = 0;
    const home = setRank(EQUATOR.slice());
    bpTS[home] = 0; queue[tail++] = home;
    while (head < tail) {
      const s = queue[head++];
      const t = (s / N_SLICE) | 0, sl = s % N_SLICE;
      const d = bpTS[s] + 1;
      for (let m = 0; m < MOVES; m++) {
        const x = btwistMv[t * MOVES + m] * N_SLICE + bsliceMv[sl * MOVES + m];
        if (bpTS[x] === 255) { bpTS[x] = d; queue[tail++] = x; }
      }
    }
    bpts = bpTS;
  }
  {
    const bpFS = new Uint8Array(N_FLIP * N_SLICE).fill(255);
    const queue = new Int32Array(N_FLIP * N_SLICE);
    let head = 0, tail = 0;
    const home = setRank(EQUATOR.slice());
    bpFS[home] = 0; queue[tail++] = home;
    while (head < tail) {
      const s = queue[head++];
      const f = (s / N_SLICE) | 0, sl = s % N_SLICE;
      const d = bpFS[s] + 1;
      for (let m = 0; m < MOVES; m++) {
        const x = bflipMv[f * MOVES + m] * N_SLICE + bsliceMv[sl * MOVES + m];
        if (bpFS[x] === 255) { bpFS[x] = d; queue[tail++] = x; }
      }
    }
    bpfs = bpFS;
  }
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
      const ordRow = ord * MOVES, cpRow = c * MOVES;
      for (let i = 0; i < MOVES2.length; i++) {
        const m = MOVES2[i];
        const x = bordMv[ordRow + m] * N_PERM8 + bcpMv[cpRow + m];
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
      const ordRow = ord * MOVES, feRow = e * MOVES;
      for (let i = 0; i < MOVES2.length; i++) {
        const m = MOVES2[i];
        const x = bordMv[ordRow + m] * N_PERM8 + bfeMv[feRow + m];
        if (bpEdge[x] === 255) { bpEdge[x] = d; queue2[tail++] = x; }
      }
    }
  }

  // The smallest distance the second phase's tables hold: the lower bound on the length of any second phase.
  minPhase2 = 255;
  for (let i = 0; i < bpCorner.length; i++) {
    const v = bpCorner[i];
    if (v > 0 && v < minPhase2) minPhase2 = v;
  }
  for (let i = 0; i < bpEdge.length; i++) {
    const v = bpEdge[i];
    if (v > 0 && v < minPhase2) minPhase2 = v;
  }
  minPhase2Table = minPhase2;

  mark('pruning tables');
  mark('done');
  T = {
    twistMv: btwistMv, flipMv: bflipMv, sliceMv: bsliceMv,
    ordMv: bordMv, cpMv: bcpMv, feMv: bfeMv,
    pTwist: bpTwist, pFlip: bpFlip, pTF: bptf, pTS: bpts, pFS: bpfs, pCorner: bpCorner, pEdge: bpEdge,
  };
  pTwist = bpTwist; pFlip = bpFlip; pTF = bptf; pTS = bpts; pFS = bpfs; pCorner = bpCorner; pEdge = bpEdge;
  twistMv = btwistMv; flipMv = bflipMv; sliceMv = bsliceMv;
  ordMv = bordMv; cpMv = bcpMv; feMv = bfeMv;
  return T;
}

// ---------------------------------------------------------------- the search

// The frames of the searches: the state of each level of the stack.  The two searches have their own frames,
// since the second phase runs inside the first.
const p2Ord = new Int32Array(128), p2Cp = new Int32Array(128), p2Fe = new Int32Array(128);
const p2Left = new Int8Array(128), p2Last = new Int8Array(128), p2Next = new Int8Array(128);
const p2Bound = new Uint8Array(128);
const p1Twist = new Int32Array(64), p1Flip = new Int32Array(64), p1Slice = new Int32Array(64);
const p1Bound = new Uint8Array(64);
const p1Cp = new Int32Array(64), p1Ep = new Int8Array(64 * 12);
const p1Last = new Int8Array(64), p1Next = new Int8Array(64);

/** The path of the solution being looked for. */
const path = new Int8Array(128);
/** The path of the second phase, and the shortest one found so far. */
const p2Path = new Int8Array(128), p2Best = new Int8Array(128);
let p2BestLen = 0;

/** The number of states the search visited, and the limit on it. */
let visited = 0;
let nodeLimit = Infinity;
/** Whether the search should stop: 0 to carry on, 1 when the budget is spent. */
let stopSearch = 0;

/** The best solution found so far, and its length. */
let bestPath = new Int8Array(128);
let bestLen = 0;

/** The counters of the search, for the tests. */
let nPhase1 = 0, nPhase2 = 0, nGoals = 0;
let goals = 0;



/** The cube being solved, and the tables. */
let startCube: CubieState;
let tab: Tables;

// The tables the searches read, kept at the top level so that the hot loops read a plain variable.
var pTwist: Uint8Array, pFlip: Uint8Array, pTF: Uint8Array, pTS: Uint8Array, pFS: Uint8Array;
var pCorner: Uint8Array, pEdge: Uint8Array;
var twistMv: Int32Array, flipMv: Int32Array, sliceMv: Int32Array;
var ordMv: Int32Array, cpMv: Int32Array, feMv: Int32Array;

/**
 * The lower bound on the moves the first phase still needs.
 *
 * The twist and the flip are bound together, since the two change under a move independently of one another and
 * their joint distance is a tighter bound than either of the two distances by itself.  The equatorial edges are
 * bound with each of them as well.
 */
function bound1(twist: number, flip: number, slice: number): number {
  const a = pTF[twist * N_FLIP + flip];
  const b = pTS[twist * N_SLICE + slice];
  const c = pFS[flip * N_SLICE + slice];
  let m = a > b ? a : b;
  return m > c ? m : c;
}

/**
 * The lower bound on the moves the second phase still needs.
 *
 * The tables hold the distance of a state in the second phase's own coordinates, one for the corners and one for
 * the frame edges.  A state the second phase's moves cannot reach at all has no distance, and the table says so
 * with 255.
 */
function bound2(ord: number, cp: number, fe: number): number {
  const a = pCorner[ord * N_PERM8 + cp];
  const b = pEdge[ord * N_PERM8 + fe];
  return a > b ? a : b;
}

/**
 * The second phase's search: the shortest of the solutions of at most `limit` moves.
 *
 * Answers the number of moves of the shortest solution, or -1 when there is none.
 *
 * The bound is the pruning tables' distances, which are lower bounds on the moves still needed, so a branch that
 * cannot be finished is cut at once.  The bound is zero exactly when the cube is solved, so the tables tell the
 * search when it has arrived.  A branch that cannot be shorter than the shortest solution found so far is cut as
 * well, so the search finds the shortest solution in one pass and not the first one it comes across.
 *
 * The search keeps its own stack rather than recursing, so that a deep branch cannot overflow the stack.
 */
/**
 * The second phase's search: the shortest run of the second phase's moves that finishes the cube.
 *
 * The search is by deepening: the length of the second phase is tried from the length the tables' bound gives,
 * one move at a time, and the first length that works is the shortest there is.  Each length is a bounded search
 * of its own, so the work done is one search per length rather than one search over all of them at once.
 */
function phase2(ord: number, cp: number, fe: number, maxLen: number): number {
  if (maxLen < 0) return -1;
  const d2min = bound2(ord, cp, fe);
  for (let d2 = d2min; d2 <= maxLen; d2++) {
    if (phase2At(ord, cp, fe, d2)) return p2BestLen;
    if (stopSearch) return -1;
  }
  return -1;
}

/**
 * The second phase's search for one length: whether the cube can be finished in `d2` moves of the second phase's
 * moves, and the moves themselves.
 */
function phase2At(ord: number, cp: number, fe: number, d2: number): boolean {
  const fOrd = p2Ord, fCp = p2Cp, fFe = p2Fe, fLeft = p2Left, fLast = p2Last, fNext = p2Next;
  const fBound = p2Bound;
  const fCorner = pCorner, fEdge = pEdge;
  const fOrdMv = ordMv, fCpMv = cpMv, fFeMv = feMv;
  let depth = 0;
  fOrd[0] = ord; fCp[0] = cp; fFe[0] = fe; fLeft[0] = d2; fLast[0] = 6; fNext[0] = NEXT2_START[6];
  fBound[0] = bound2(ord, cp, fe);

  for (;;) {
    visited++;
    const o = fOrd[depth], c = fCp[depth], e = fFe[depth], l = fLeft[depth], lt = fLast[depth];
    // The bound of this state: the moves the second phase still needs at least.  It was read when the state was
    // entered, so that no node reads the tables twice.
    const b = fBound[depth];
    if (b === 0) {
      // The cube is solved: the moves of the path are the second phase of a solution.
      p2BestLen = depth;
      for (let i = 0; i < depth; i++) p2Best[i] = p2Path[i];
      return true;
    }
    if (b > l) {
      // The branch cannot be finished in the moves it has left.
      depth--;
      if (depth < 0) return false;
      if (visited > nodeLimit) { stopSearch = 1; return false; }
      continue;
    }
    const start = NEXT2_START[lt], end = start + NEXT2_LEN[lt];
    let i = fNext[depth];
    let moved = false;
    while (i < end) {
      const m = NEXT2_FLAT[i];
      i++;
      const no = fOrdMv[o * MOVES + m], nc = fCpMv[c * MOVES + m], ne = fFeMv[e * MOVES + m];
      // The bound of the state the move leads to: a branch that cannot be finished in the moves it would have
      // left is not entered at all.
      let nb = fCorner[no * N_PERM8 + nc];
      const nb2 = fEdge[no * N_PERM8 + ne];
      if (nb2 > nb) nb = nb2;
      if (nb > l - 1) continue;
      fNext[depth] = i;
      p2Path[depth] = m;
      depth++;
      fOrd[depth] = no; fCp[depth] = nc; fFe[depth] = ne; fBound[depth] = nb;
      fLeft[depth] = l - 1; fLast[depth] = (m / 3) | 0; fNext[depth] = NEXT2_START[fLast[depth]];
      moved = true;
      break;
    }
    if (moved) {
      if (visited > nodeLimit) { stopSearch = 1; return false; }
      continue;
    }
    // No move left at this level: backtrack.
    depth--;
    if (depth < 0) return false;
    if (visited > nodeLimit) { stopSearch = 1; return false; }
  }
}

/**
 * The edges' state at the end of the path of the first phase.
 *
 * The edges are not carried along the search, since that costs a copy of twelve positions at every node, and the
 * goals are far rarer than the nodes.  The path is applied to the start's edges instead, which is done only at a
 * goal.
 */
function goalEdges(depth: number): Int8Array {
  const ep = new Int8Array(12);
  for (let i = 0; i < 12; i++) ep[i] = startCube.ep[i];
  const next = new Int8Array(12);
  for (let d = 0; d < depth; d++) {
    const em = EDGE_MOVE[path[d]];
    for (let q = 0; q < 12; q++) next[em[q]] = ep[q];
    ep.set(next);
  }
  return ep;
}

/**
 * The corners' permutation at the end of the path of the first phase.
 *
 * The corners' permutation is not carried along the search, since reading the corners' move table at every node
 * costs more than it saves; the path is applied to the start's corners instead, which is done only at a goal.
 */
function goalCorners(depth: number): number {
  const cp = new Int8Array(8);
  for (let i = 0; i < 8; i++) cp[i] = startCube.cp[i];
  const next = new Int8Array(8);
  for (let d = 0; d < depth; d++) {
    const cm = CORNER_MOVE[path[d]];
    for (let q = 0; q < 8; q++) next[cm[q]] = cp[q];
    cp.set(next);
  }
  return cpOf({ cp, co: new Int8Array(8), ep: new Int8Array(12), eo: new Int8Array(12) });
}

/**
 * The first phase's search: the states the second phase can finish.
 *
 * The first phase's goal is the twist zero, the flip zero and the equatorial edges home, which is where the
 * pruning table's distance is zero.  The search looks for a first phase of at most `maxDepth` moves, and at every
 * goal it starts the second phase with the moves that are left of the whole solution's length, `total`.
 *
 * The corners' permutation is carried along the search, since it is the same whatever the edges do.  The edges
 * are carried as well, since the order of the equatorial edges among their positions and the permutation of the
 * frame edges are wanted at the goal.
 *
 * The search keeps its own stack rather than recursing, so that a deep branch cannot overflow the stack.
 */
function phase1(twist: number, flip: number, slice: number, d1: number, cp: number, total: number): void {
  // The tables the search reads are taken into locals, so that the loop reads a plain local and not a module
  // level variable that a call could change.
  const fTwist = p1Twist, fFlip = p1Flip, fSlice = p1Slice, fBound = p1Bound, fCp = p1Cp;
  const fLast = p1Last, fNext = p1Next;
  const fTF = pTF, fTS = pTS, fFS = pFS;
  const fTwistMv = twistMv, fFlipMv = flipMv, fSliceMv = sliceMv;
  let depth = 0;
  fTwist[0] = twist; fFlip[0] = flip; fSlice[0] = slice;
  fBound[0] = bound1(twist, flip, slice);
  fLast[0] = 6; fNext[0] = NEXT1_START[6];

  for (;;) {
    visited++;
    const lt = fLast[depth];
    const t0 = fTwist[depth], f0 = fFlip[depth], s0 = fSlice[depth];
    let b = fTF[t0 * N_FLIP + f0];
    const b0 = fTS[t0 * N_SLICE + s0];
    if (b0 > b) b = b0;
    const b1 = fFS[f0 * N_SLICE + s0];
    if (b1 > b) b = b1;
    const left = d1 - depth;
    if (b === 0 && depth === d1) {
      // The goal of the first phase, reached in exactly `d1` moves.  The second phase may only be started when
      // the last move of the first phase
      // is not one of the second phase's moves: those moves keep the twist, the flip and the equatorial edges
      // where they are, so a first phase that ended with one of them had already reached its goal a move earlier,
      // and the second phase was started from there with at least as much room.
      if (depth === 0 || !MOVES2.includes(path[depth - 1])) {
        nGoals++;
        goals++;
        // The edges' state at the goal: the edges of the start with the moves of the path applied.
        const ep = goalEdges(depth);
        const ord = ordOfEdgesAt(ep, 0);
        const fe = feOfEdgesAt(ep, 0);
        const cp = goalCorners(depth);
        const b2 = bound2(ord, cp, fe);
        // The bound on the second phase is the smallest one the goals have shown.  Every goal is followed by a
        // second phase of at least that many moves, so a first phase deeper than the shortest solution's length
        // less that bound cannot lead to a shorter solution.
        if (b2 > 0 && b2 < minPhase2) minPhase2 = b2;
        if (process.env.TRACE3 && nGoals < 6) console.error('goal depth', depth, 'ord', ord, 'cp', cp, 'fe', fe, 'b2', b2, 'room', total - depth, 'total', total);
        // The whole solution may be at most `total` moves long, so the second phase may use at most
        // `total - depth` of them.
        if (b2 <= total - depth) {
          const l2 = phase2(ord, cp, fe, total - depth);
          if (l2 >= 0 && depth + l2 < bestLen) {
            bestLen = depth + l2;
            bestPath = Int8Array.from(Array.from(path.slice(0, depth)).concat(Array.from(p2Best.slice(0, l2))));
          }
        }
      }
      // The first phase ends at the goal: the branch goes no further.
      depth--;
      if (depth < 0) return;
      if (stopSearch) return;
      continue;
    }
    if (b > left) {
      // The branch cannot reach the goal in the moves it has left.
      depth--;
      if (depth < 0) return;
      if (stopSearch) return;
      continue;
    }
    // The branch needs at least `b` more moves of the first phase, and the second phase that follows it needs at
    // least `minPhase2` moves, so a whole solution of more than `total` moves cannot come of it.  The bound on the
    // second phase is the shortest one a goal has shown, so it tightens as the goals come in.
    if (depth + b > d1) {
      depth--;
      if (depth < 0) return;
      if (stopSearch) return;
      continue;
    }
    const t = fTwist[depth], f = fFlip[depth], sl = fSlice[depth];
    const start = NEXT1_START[lt], end = start + NEXT1_LEN[lt];
    let i = fNext[depth];
    let moved = false;
    while (i < end) {
      const m = NEXT1_FLAT[i];
      i++;
      const nt = fTwistMv[t * MOVES + m], nf = fFlipMv[f * MOVES + m], ns = fSliceMv[sl * MOVES + m];
      // The bound of the state the move leads to, read straight from the three tables.  A branch that cannot
      // reach the goal in the moves it would have left is not entered at all.
      // The bound of the state the move leads to: the largest of the three tables' distances.  The joint
      // twist-and-flip table is the tightest, so it is read first and the other two are read only when the
      // branch still looks possible.
      let nb = fTF[nt * N_FLIP + nf];
      if (nb <= left - 1) {
        const b3 = fTS[nt * N_SLICE + ns];
        if (b3 > nb) nb = b3;
        const b4 = fFS[nf * N_SLICE + ns];
        if (b4 > nb) nb = b4;
      }
      if (nb > left - 1) continue;
      fNext[depth] = i;
      path[depth] = m;
      depth++;
      fTwist[depth] = nt; fFlip[depth] = nf; fSlice[depth] = ns;
      fLast[depth] = (m / 3) | 0; fNext[depth] = NEXT1_START[fLast[depth]];
      moved = true;
      break;
    }
    if (moved) {
      if (visited > nodeLimit) { stopSearch = 1; return; }
      continue;
    }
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
 * The search is over the length of the whole solution, from the shortest to the longest.  A solution of `total`
 * moves has a first phase of at most `total - 1` moves and a second phase of the rest, so the first phase's
 * search is run once for each `total`, to the depth of `total - 1` moves, and at every goal the second phase's
 * search is given the moves that are left.
 *
 * The first phase's bound does not know what the second phase will need, so the searches get deeper and more
 * expensive as `total` grows, and they are run in the order of the length wanted: the first `total` that yields a
 * solution holds the shortest one.  The search keeps the best solution it has found and stops as soon as the
 * budget is spent.
 */
export function solve(cube: CubieState, maxLength: number, limit: number): Int8Array | null {
  return solveUpTo(cube, maxLength, limit, maxLength + 1);
}

/**
 * Searches the cube for a solution shorter than `cap`, and answers it with the moves.
 *
 * The search keeps the shortest solution it finds, and `cap` says how short a solution has to be to be worth
 * keeping: the search prunes the branches that cannot reach the goal in the moves it has left, and the whole
 * solution may be at most `cap` moves long.  So a cap that is one move under the best solution known makes the
 * search look only for the shorter ones.
 */
export function solveUpTo(cube: CubieState, maxLength: number, limit: number, cap: number): Int8Array | null {
  tab = buildTables();
  startCube = cube;
  visited = 0;
  nodeLimit = limit;
  stopSearch = 0;
  bestLen = cap < maxLength + 1 ? cap : maxLength + 1;
  bestPath = new Int8Array(128);
  nPhase1 = 0; nPhase2 = 0; nGoals = 0;
  minPhase2 = minPhase2Table;

  const twist = twistOf(cube), flip = flipOf(cube), slice = sliceOf(cube);
  const cp = cpOf(cube);

  // The shortest first phase the bound allows, and the shortest whole solution: the first phase's moves and
  // at least one move of the second phase.
  const minD1 = bound1(twist, flip, slice);

  // The search is over the length of the first phase.  A first phase of `d1` moves is followed by a second phase
  // of at least one move, so the shortest whole solution is at least `minD1 + 1` moves long, and the first phase
  // is deepened one move at a time: every first phase of `d1` moves is looked at, and at each of them the second
  // phase's search finds the shortest solution that follows it.
  for (let d1 = minD1; d1 < bestLen && d1 <= maxLength; d1++) {
    // The first phase of `d1` moves is followed by a second phase of at least `minPhase2` moves, so a solution
    // shorter than the best one found has a first phase of at most `bestLen - 1 - minPhase2` moves.
    if (d1 + minPhase2 > bestLen - 1) break;
    phase1(twist, flip, slice, d1, cp, bestLen - 1);
    if (stopSearch === 1) break;
    if (process.env.TRACE) console.error('d1=' + d1, 'p1', nPhase1, 'p2', nPhase2, 'best', bestLen, 'goals', nGoals);
  }
  if (bestLen >= cap || bestLen > maxLength) return null;
  return bestPath;
}

/** Whether the equatorial edges are home, for the tests. */
export function _sliceHome(st: CubieState): boolean {
  for (let p = 0; p < 12; p++) {
    const piece = st.ep[p];
    const isEquator = piece === 4 || piece === 5 || piece === 6 || piece === 7;
    const isHome = piece === EQUATOR[0] || piece === EQUATOR[1] || piece === EQUATOR[2] || piece === EQUATOR[3];
    if (isEquator !== isHome) return false;
  }
  return true;
}

/**
 * The smallest depth at which the first phase's goal is met, for the tests.
 *
 * The first phase's search is run for each depth in turn, and the depth at which the first goal is met is
 * answered.
 */
export function _minPhase1Depth(cube: CubieState, limit: number): number {
  buildTables();
  startCube = cube;
  const twist = twistOf(cube), flip = flipOf(cube), slice = sliceOf(cube);
  const cp = cpOf(cube);
  const minD1 = bound1(twist, flip, slice);
  for (let d1 = minD1; d1 <= limit; d1++) {
    visited = 0; nodeLimit = Infinity; stopSearch = 0;
    goals = 0;
    phase1(twist, flip, slice, d1, cp, 99);
    if (goals > 0) return d1;
  }
  return -1;
}

/** The twist of a cube, for the tests. */
export function _twistOf(st: CubieState): number { return twistOf(st); }
/** The flip of a cube, for the tests. */
export function _flipOf(st: CubieState): number { return flipOf(st); }
/** The slice of a cube, for the tests. */
export function _sliceOf(st: CubieState): number { return sliceOf(st); }

/** The rank of a tuple, for the tests. */
export function _tupleRank(pos: number[], k: number, n: number): number { return tupleRank(pos, k, n); }
/** The tuple of a rank, for the tests. */
export function _unrankTuple(rank: number, k: number, n: number): number[] { return unrankTuple(rank, k, n); }

/** The order of the equatorial edges among their positions, for a cube. */
export function _ordOf(st: CubieState): number { return ordOf(st); }
/** The corners' permutation, for a cube. */
export function _cpOf(st: CubieState): number { return cpOf(st); }
/** The frame edges' permutation, for a cube. */
export function _feOf(st: CubieState): number { return feOf(st); }
/** The tables, for the tests. */
export function _tables(): Tables { return buildTables(); }

/** The state the last phase-2 search ended in, for the tests. */
export const _p2State = { ord: 0, cp: 0, fe: 0, path: [] as number[] };



/** The number of states the last search visited. */
export function visitedCount(): number {
  return visited;
}

// ---------------------------------------------------------------- the multi-axis search

/**
 * The three frames the search runs in.
 *
 * The two-phase search always takes the U and D faces as the polar pair, so it always looks for a solution of
 * the same shape.  Turning the cube in space before the search makes it look for a solution of another shape,
 * and the shortest of the three is the answer.  The three are the frames that put each of the three pairs of
 * opposite faces in the U and D places.
 */
const FRAME_SETS: number[][] = [
  [0, 4, 8],
  [0, 4, 8, 1, 5, 9],
  [0, 4, 8, 2, 6, 10, 3, 7, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
];
let frameSet = 0;

/**
 * Solves the cube in three frames and keeps the shortest solution.
 *
 * The cube is turned by each of the three rotations, the search runs on the turned cube, and the moves of the
 * solution are renamed back to the cube's own faces.  Each search gets a share of the budget of states.
 */
export function setFrameSet(i: number): void { frameSet = i; }

export function solveMulti(cube: CubieState, maxLength: number, limit: number): Int8Array | null {
  let best: Int8Array | null = null;
  let spent = 0;
  const frames = FRAME_SETS[frameSet].map((k) => ROTATIONS[k]);
  const share = Math.floor(limit / frames.length);
  for (let i = 0; i < frames.length; i++) {
    const r = frames[i];
    const turned = rotateState(cube, r);
    // The frames share the budget of states.  Each frame is given a share, and what it does not use is left
    // for the frames after it, so a frame that finds its answer early does not waste the rest.
    const left = limit - spent;
    if (left <= 0) break;
    const reserve = share * (frames.length - 1 - i);
    const budget = left - reserve < share ? left - reserve : share;
    if (budget <= 0) break;
    // The search is told how short a solution has to be to be worth keeping, so a frame that comes after a good
    // solution looks only for the shorter ones and prunes far more of its branches.
    const cap = best === null ? maxLength + 1 : best.length;
    const s = solveUpTo(turned, maxLength, budget, cap);
    spent += visited;
    if (s === null || s.length >= cap) continue;
    const back = new Int8Array(s.length);
    for (let k = 0; k < s.length; k++) back[k] = r.inv[(s[k] / 3) | 0] * 3 + (s[k] % 3);
    best = back;
  }
  return best;
}
