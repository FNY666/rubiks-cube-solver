// The entry: it solves the ten cubes of the set.
//
// Each instance's input is /input/<id>/cube.txt, a facelet string of a scrambled 3x3x3 cube; the answer is
// /output/<id>/solution.txt, the moves that solve it, in the half-turn metric (U, R, F, D, L and B, each with
// 2 or ' for a half or a counter-clockwise turn), separated by white space.
//
// The solver is the two-phase search of src/solver.ts, run in three frames of the cube.  It counts the states it visits and never reads a clock,
// so two runs of the program answer the same cubes the same way.  The budget of states it may visit is a fixed
// number, so the work does not depend on how fast the machine is.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

import { fromFacelets, MOVE_NAMES } from './src/cube.ts';
import { solveMulti } from './src/solver.ts';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

/**
 * The number of states the search may visit for one cube.
 *
 * The whole set has a wall budget of sixty seconds, and ten cubes share it.  The budget is a count of states and
 * not a time, so the program answers the same cubes the same way however fast the machine is.  The search finds
 * a solution well before the budget is spent; what is left of it only makes the solution shorter.
 *
 * The budget is set so that the set is answered in about half of the wall budget on this machine, which leaves
 * room for a slower machine: a run that runs past the wall budget is timed out and earns nothing at all.
 */
const NODE_BUDGET = 6_000_000;

/** The longest solution the program will write. */
const MAX_LENGTH = 22;

/**
 * The budget the search is given a second time, if it found nothing the first time.
 *
 * A cube that is left unanswered earns nothing and takes the whole entry's reward with it, so the search is
 * given a second, larger budget rather than left to fail.  The budget is a count of states, so the answer does
 * not depend on how fast the machine is.
 */
const RETRY_BUDGET = 24_000_000;

for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  mkdirSync(join(O, id), { recursive: true });
  if (cube === null) {
    // A cube that does not parse: there is nothing to answer, but the file has to be there.
    writeFileSync(join(O, id, 'solution.txt'), '\n');
    continue;
  }
  let moves = solveMulti(cube, MAX_LENGTH, NODE_BUDGET);
  if (moves === null) {
    // The search found nothing within its budget: it is given a larger one.
    moves = solveMulti(cube, MAX_LENGTH, RETRY_BUDGET);
  }
  if (moves === null) {
    writeFileSync(join(O, id, 'solution.txt'), '\n');
    continue;
  }
  const text2 = Array.from(moves, (m) => MOVE_NAMES[m]).join(' ') + '\n';
  writeFileSync(join(O, id, 'solution.txt'), text2);
}
