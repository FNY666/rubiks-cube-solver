// The 3x3x3 cube of this competition, derived from its geometry.
//
// The facelet string (cube.txt) is Kociemba's: 54 letters, the faces in the order U, R, F, D, L, B, nine facelets
// each, read row by row as the face is seen from outside the cube, U up for R, F, L and B, F at the bottom of U's
// picture and F at the top of D's.  This module builds that net from 3D coordinates and derives everything else
// from it: which facelets belong to which corner and edge piece, and what each of the 18 moves does.
//
// The cube state is the usual cubie model: cp[8] and co[8] for the corners (which piece sits where, and how it is
// turned), ep[12] and eo[12] for the edges.  A corner piece's three stickers keep their cyclic order, so its
// orientation is the shift of that cycle; an edge piece's two stickers flip, so its orientation is 0 or 1.

export const FACES = 'URFDLB';

/** The outward normal of each face. */
const NORMALS: number[][] = [
  [0, 1, 0],   // U
  [1, 0, 0],   // R
  [0, 0, 1],   // F
  [0, -1, 0],  // D
  [-1, 0, 0],  // L
  [0, 0, -1],  // B
];
/** In the net, the direction to the right of each face (as the face is seen from outside). */
const RIGHT: number[][] = [
  [1, 0, 0],   // U
  [0, 0, -1],  // R
  [1, 0, 0],   // F
  [1, 0, 0],   // D
  [0, 0, 1],   // L
  [-1, 0, 0],  // B
];
/** In the net, the direction downwards of each face (as the face is seen from outside). */
const DOWN: number[][] = [
  [0, 0, 1],   // U: F at the bottom of U's picture
  [0, -1, 0],  // R
  [0, -1, 0],  // F
  [0, 0, -1],  // D: F at the top of D's picture
  [0, -1, 0],  // L
  [0, -1, 0],  // B
];

const dot = (a: number[], b: number[]) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a: number[], b: number[]) => [
  a[1] * b[2] - a[2] * b[1],
  a[2] * b[0] - a[0] * b[2],
  a[0] * b[1] - a[1] * b[0],
];

/** The point of the facelet (face f, row r, column c) of the net. */
function faceletPoint(f: number, r: number, c: number): number[] {
  const n = NORMALS[f], ri = RIGHT[f], dn = DOWN[f];
  return [
    n[0] + (c - 1) * ri[0] + (r - 1) * dn[0],
    n[1] + (c - 1) * ri[1] + (r - 1) * dn[1],
    n[2] + (c - 1) * ri[2] + (r - 1) * dn[2],
  ];
}

/** The eight corner positions and the twelve edge positions, as points of the cube's surface. */
const CORNER_POINTS: number[][] = [];
for (const x of [-1, 1]) for (const y of [-1, 1]) for (const z of [-1, 1]) CORNER_POINTS.push([x, y, z]);
const EDGE_POINTS: number[][] = [];
for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) {
  for (const s1 of [-1, 1]) for (const s2 of [-1, 1]) {
    const p = [0, 0, 0];
    p[i] = s1; p[j] = s2;
    EDGE_POINTS.push(p);
  }
}

/** The facelet of face f at the point p (the point lies on that face). */
function faceletAt(f: number, p: number[]): number {
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const q = faceletPoint(f, r, c);
    if (q[0] === p[0] && q[1] === p[1] && q[2] === p[2]) return f * 9 + r * 3 + c;
  }
  throw new Error('no facelet at that point');
}

/**
 * The facelets of each corner position, in the cyclic order the three stickers run around the corner (the same way
 * round for every corner, seen from outside), and the two facelets of each edge position, in a fixed order (the
 * U/D face first, then the F/B face, then the R/L face).
 */
export const CORNER_FACELETS: number[][] = [];
export const EDGE_FACELETS: number[][] = [];
{
  for (const p of CORNER_POINTS) {
    const faces: number[] = [];
    for (let f = 0; f < 6; f++) if (dot(p, NORMALS[f]) > 0) faces.push(f);
    if (faces.length !== 3) throw new Error('a corner has not three faces');
    // Order the three faces counter-clockwise seen from outside the corner: a basis (u, v) of the plane
    // perpendicular to the corner's outward direction p, and the angle each face's normal makes in it.
    const ex = Math.abs(p[0]) === 1 ? [1, 0, 0] : [0, 1, 0];
    let u = cross(p, ex);
    const len = Math.hypot(u[0], u[1], u[2]);
    u = [u[0] / len, u[1] / len, u[2] / len];
    const v = cross(p, u);
    faces.sort((x, y) => {
      const nx = NORMALS[x], ny = NORMALS[y];
      return Math.atan2(dot(nx, v), dot(nx, u)) - Math.atan2(dot(ny, v), dot(ny, u));
    });
    // The three facelets of a corner are listed with the top or bottom face first.  A corner's orientation is
    // then where its top or bottom sticker sits among them, and the turns of the top and bottom faces leave it
    // alone: the top and bottom facelets are the first of their corners' lists, and a corner keeps its top or
    // bottom sticker on the top or bottom face.
    const up = faces.findIndex((f) => NORMALS[f][1] !== 0);
    const rotated = faces.slice(up).concat(faces.slice(0, up));
    CORNER_FACELETS.push(rotated.map((f) => faceletAt(f, p)));
  }
  for (const p of EDGE_POINTS) {
    const faces: number[] = [];
    for (let f = 0; f < 6; f++) if (dot(p, NORMALS[f]) > 0) faces.push(f);
    if (faces.length !== 2) throw new Error('an edge has not two faces');
    const axis = (f: number) => (NORMALS[f][1] !== 0 ? 0 : NORMALS[f][2] !== 0 ? 1 : 2);
    faces.sort((x, y) => axis(x) - axis(y));
    EDGE_FACELETS.push(faces.map((f) => faceletAt(f, p)));
  }
}

/**
 * The facelet permutation of one clockwise turn of face f: perm[from] = to.  A sticker travels with its face:
 * the turn carries the sticker's normal to the normal of the face it lands on.
 */
function facePermutation(f: number): Int32Array {
  const n = NORMALS[f];
  const perm = new Int32Array(54);
  const turn = (v: number[]) => {
    const cr = cross(n, v), d = dot(n, v);
    return [-cr[0] + n[0] * d, -cr[1] + n[1] * d, -cr[2] + n[2] * d];
  };
  for (let idx = 0; idx < 54; idx++) {
    const ff = (idx / 9) | 0, rr = ((idx % 9) / 3) | 0, cc = idx % 3;
    const p = faceletPoint(ff, rr, cc);
    if (dot(p, n) !== 1) { perm[idx] = idx; continue; }
    const q = turn(p);
    const nf = turn(NORMALS[ff]);
    let gf = -1;
    for (let g = 0; g < 6; g++) if (NORMALS[g][0] === nf[0] && NORMALS[g][1] === nf[1] && NORMALS[g][2] === nf[2]) gf = g;
    if (gf < 0) throw new Error('a turn carries a face to no face');
    perm[idx] = faceletAt(gf, q);
  }
  return perm;
}

const compose = (p: Int32Array, q: Int32Array): Int32Array => {
  const r = new Int32Array(54);
  for (let i = 0; i < 54; i++) r[i] = q[p[i]];
  return r;
};

/** The 18 moves: face * 3 + power, a power of 0 a quarter turn, 1 a half turn, 2 a counter-clockwise quarter turn. */
export const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];

/** The facelet permutation of each of the 18 moves. */
export const MOVE_PERM: Int32Array[] = [];
{
  const facePerms: number[][] = [];
  for (let f = 0; f < 6; f++) facePerms.push(facePermutation(f));
  for (let f = 0; f < 6; f++) {
    let perm = facePerms[f];
    for (let power = 0; power < 3; power++) {
      MOVE_PERM.push(perm);
      perm = compose(perm, facePerms[f]);
    }
  }
}

/** The colour of every facelet of the solved cube, by face (0 to 5). */
export const SOLVED_FACELETS = (() => {
  const out = new Uint8Array(54);
  for (let i = 0; i < 6; i++) for (let j = 0; j < 9; j++) out[i * 9 + j] = i;
  return out;
})();

/** The colours of the three stickers of each corner piece, in the piece's own cyclic order. */
const CORNER_COLORS = CORNER_FACELETS.map((fl) => fl.map((f) => SOLVED_FACELETS[f]));
/** The colours of the two stickers of each edge piece, in the piece's own order. */
const EDGE_COLORS = EDGE_FACELETS.map((fl) => fl.map((f) => SOLVED_FACELETS[f]));

export interface CubieState {
  cp: Int8Array; co: Int8Array; ep: Int8Array; eo: Int8Array;
}

export function newState(): CubieState {
  return {
    cp: Int8Array.from({ length: 8 }, (_, i) => i),
    co: new Int8Array(8),
    ep: Int8Array.from({ length: 12 }, (_, i) => i),
    eo: new Int8Array(12),
  };
}

/**
 * The cube a facelet string names, or null when it names none.  A corner piece's sticker i sits in the position's
 * slot (i + orientation) mod 3; an edge piece's stickers are in order or swapped.
 */
export function fromFacelets(s: string): CubieState | null {
  if (s.length !== 54) return null;
  const f = new Uint8Array(54);
  for (let i = 0; i < 54; i++) {
    const c = FACES.indexOf(s[i]);
    if (c < 0) return null;
    f[i] = c;
  }
  const st = newState();
  const usedC = new Set<number>(), usedE = new Set<number>();
  for (let p = 0; p < 8; p++) {
    const fl = CORNER_FACELETS[p];
    const seen = [f[fl[0]], f[fl[1]], f[fl[2]]];
    let piece = -1, orient = -1;
    for (let q = 0; q < 8 && piece < 0; q++) {
      const col = CORNER_COLORS[q];
      for (let o = 0; o < 3; o++) {
        let ok = true;
        for (let i = 0; i < 3; i++) if (col[i] !== seen[(i + o) % 3]) { ok = false; break; }
        if (ok) { piece = q; orient = o; break; }
      }
    }
    if (piece < 0 || usedC.has(piece)) return null;
    usedC.add(piece);
    st.cp[p] = piece; st.co[p] = orient;
  }
  for (let p = 0; p < 12; p++) {
    const fl = EDGE_FACELETS[p];
    const seen = [f[fl[0]], f[fl[1]]];
    let piece = -1, orient = -1;
    for (let q = 0; q < 12 && piece < 0; q++) {
      const col = EDGE_COLORS[q];
      if (col[0] === seen[0] && col[1] === seen[1]) { piece = q; orient = 0; }
      else if (col[0] === seen[1] && col[1] === seen[0]) { piece = q; orient = 1; }
    }
    if (piece < 0 || usedE.has(piece)) return null;
    usedE.add(piece);
    st.ep[p] = piece; st.eo[p] = orient;
  }
  return st;
}

/** The facelet string of a cubie state. */
export function toFacelets(st: CubieState): string {
  const out = new Uint8Array(54);
  out.set(SOLVED_FACELETS);
  for (let p = 0; p < 8; p++) {
    const fl = CORNER_FACELETS[p], col = CORNER_COLORS[st.cp[p]];
    for (let i = 0; i < 3; i++) out[fl[(i + st.co[p]) % 3]] = col[i];
  }
  for (let p = 0; p < 12; p++) {
    const fl = EDGE_FACELETS[p], col = EDGE_COLORS[st.ep[p]];
    out[fl[st.eo[p]]] = col[0];
    out[fl[1 - st.eo[p]]] = col[1];
  }
  let s = '';
  for (let i = 0; i < 54; i++) s += FACES[out[i]];
  return s;
}

/**
 * Where a piece at each corner position goes under each move, and how its orientation shifts.  The tables are
 * source-indexed: CORNER_MOVE[m][p] is the position the piece at p goes to.
 */
export const CORNER_MOVE: Int32Array[] = [];
/** Where a piece at each edge position goes under each move, and whether it flips. */
export const EDGE_MOVE: Int32Array[] = [];
export const CORNER_FLIP: Int32Array[] = [];
export const EDGE_FLIP: Int32Array[] = [];
{
  // The move tables are read off the facelet permutation of the solved cube, so the cubie model agrees with the
  // facelet model by construction.
  const solvedFacelets = toFacelets(newState());
  for (let m = 0; m < 18; m++) {
    const perm = MOVE_PERM[m];
    const after = new Uint8Array(54);
    for (let i = 0; i < 54; i++) after[perm[i]] = solvedFacelets.charCodeAt(i);
    let s = '';
    for (let i = 0; i < 54; i++) s += String.fromCharCode(after[i]);
    const st = fromFacelets(s);
    if (st === null) throw new Error('a move does not give a cube');
    // The piece at position p of the solved cube is the piece p; where does it go, and how is it turned?
    const cm = new Int32Array(8), cf = new Int32Array(8);
    for (let p = 0; p < 8; p++) {
      const q = st.cp.indexOf(p as never);
      cm[p] = q;
      cf[p] = st.co[q];
    }
    const em = new Int32Array(12), ef = new Int32Array(12);
    for (let p = 0; p < 12; p++) {
      const q = st.ep.indexOf(p as never);
      em[p] = q;
      ef[p] = st.eo[q];
    }
    CORNER_MOVE.push(cm); CORNER_FLIP.push(cf);
    EDGE_MOVE.push(em); EDGE_FLIP.push(ef);
  }
}

/** The state after a move. */
export function applyMove(st: CubieState, m: number): void {
  const cm = CORNER_MOVE[m], cf = CORNER_FLIP[m], em = EDGE_MOVE[m], ef = EDGE_FLIP[m];
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let p = 0; p < 8; p++) { cp[cm[p]] = st.cp[p]; co[cm[p]] = (st.co[p] + cf[p]) % 3; }
  for (let p = 0; p < 12; p++) { ep[em[p]] = st.ep[p]; eo[em[p]] = (st.eo[p] + ef[p]) % 2; }
  st.cp = cp; st.co = co; st.ep = ep; st.eo = eo;
}

/** Whether the state is the solved cube. */
export function isSolved(st: CubieState): boolean {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}

/** The state after a list of moves, applied in the order they are written (as the checker replays them). */
export function applyMoves(st: CubieState, moves: number[]): void {
  for (let i = 0; i < moves.length; i++) applyMove(st, moves[i]);
}

// ---------------------------------------------------------------- the rotations

/**
 * A rotation of the whole cube: where each facelet goes, and which face each face becomes.
 *
 * The rotations are the twenty-four ways the cube can be turned in space, each of them a signed permutation of
 * the three axes whose determinant is one.  A rotation is used to solve the cube in a different frame: the
 * cube is rotated, the search is run on the rotated cube, and the solution is turned back, which gives
 * solutions of the same length in a different arrangement, and so a different, often shorter, one.
 */
export interface Rotation {
  /** The facelet permutation: the sticker at facelet i goes to facelet perm[i]. */
  perm: Int32Array;
  /** The face each face becomes: the face f becomes face face[f]. */
  face: Int32Array;
  /** The inverse: the face f comes from face inv[f]. */
  inv: Int32Array;
}

/** The rotations of the cube, the identity first. */
export const ROTATIONS: Rotation[] = [];
{
  const PERMS: number[][] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  const parity = (p: number[]) => {
    let swaps = 0;
    for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) if (p[i] > p[j]) swaps++;
    return swaps % 2 === 0 ? 1 : -1;
  };
  for (const p of PERMS) {
    for (let s = 0; s < 8; s++) {
      const sg = [(s & 1) ? -1 : 1, (s & 2) ? -1 : 1, (s & 4) ? -1 : 1];
      if (parity(p) * sg[0] * sg[1] * sg[2] !== 1) continue;
      // The matrix: the axis j goes to the axis p[j], with the sign sg[j].
      const mat: number[][] = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
      for (let j = 0; j < 3; j++) mat[p[j]][j] = sg[j];
      const turn = (v: number[]) => [
        mat[0][0] * v[0] + mat[0][1] * v[1] + mat[0][2] * v[2],
        mat[1][0] * v[0] + mat[1][1] * v[1] + mat[1][2] * v[2],
        mat[2][0] * v[0] + mat[2][1] * v[1] + mat[2][2] * v[2],
      ];
      const perm = new Int32Array(54);
      const face = new Int32Array(6);
      for (let f = 0; f < 6; f++) {
        const nf = turn(NORMALS[f]);
        let gf = -1;
        for (let g = 0; g < 6; g++) if (NORMALS[g][0] === nf[0] && NORMALS[g][1] === nf[1] && NORMALS[g][2] === nf[2]) gf = g;
        if (gf < 0) throw new Error('a rotation carries a face to no face');
        face[f] = gf;
      }
      for (let idx = 0; idx < 54; idx++) {
        const ff = (idx / 9) | 0, rr = ((idx % 9) / 3) | 0, cc = idx % 3;
        const q = turn(faceletPoint(ff, rr, cc));
        perm[idx] = faceletAt(face[ff], q);
      }
      const inv = new Int32Array(6);
      for (let f = 0; f < 6; f++) inv[face[f]] = f;
      ROTATIONS.push({ perm, face, inv });
    }
  }
}

/**
 * The state of the cube after it is turned by the rotation.
 *
 * The turn is done on the facelets, where it is only a permutation of the colours, and the state is read back
 * from them, so the pieces and their orientations follow the turn by construction.
 */
export function rotateState(st: CubieState, r: Rotation): CubieState {
  const s = toFacelets(st);
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) {
    const c = FACES.indexOf(s[i]);
    out[r.perm[i]] = FACES[r.face[c]];
  }
  const st2 = fromFacelets(out.join(''));
  if (st2 === null) throw new Error('a rotation does not give a cube');
  return st2;
}

/**
 * The moves of a solution of the rotated cube, as moves of the cube itself.
 *
 * A rotation carries a turn of a face to the turn of the face it becomes, so the moves are read back by the
 * rotation's inverse.
 */
export function relabelMoves(moves: Int8Array, r: Rotation): Int8Array {
  const out = new Int8Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i];
    out[i] = r.inv[(m / 3) | 0] * 3 + (m % 3);
  }
  return out;
}
