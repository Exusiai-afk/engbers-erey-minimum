// Finite certificate for the comparison lemma in proof.md. No imports beyond Node.
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';

// Return [number of maximal matchings, sum of their sizes].
// The spine has vertices 0,...,n-1. Each entry of marks adds a distinct leaf.
export function count(n, marks = []) {
  assert(Number.isSafeInteger(n) && n >= 0);
  const leaves = Array(n).fill(0n);
  for (const i of marks) {
    assert(Number.isSafeInteger(i) && 0 <= i && i < n);
    leaves[i]++;
  }
  // At vertex i the only information still needed about the prefix is
  // whether i-1 was left uncovered. No edge may have both ends uncovered.
  const memo = new Map();
  function visit(i, exposed) {
    if (i === n) return [1n, 0n];
    const key = 2 * i + Number(exposed);
    if (memo.has(key)) return memo.get(key);
    let ways = 0n, sum = 0n;
    if (!exposed && leaves[i] === 0n) [ways, sum] = visit(i + 1, true);
    if (leaves[i]) {
      const [m, s] = visit(i + 1, false);
      ways += leaves[i] * m;
      sum += leaves[i] * (s + m);
    }
    if (i + 1 < n) {
      const [m, s] = visit(i + 2, false);
      ways += m;
      sum += s + m;
    }
    memo.set(key, [ways, sum]);
    return [ways, sum];
  }
  return visit(0, false);
}

// Multiplying the generating polynomial by z adds one to every size.
const shift = ([m, s]) => [m, s + m];
const W = ([m, s], [n, t]) => s * n - m * t;
const abs = x => x < 0n ? -x : x;
const limit = d => shift(count(d - 1));
const broom = (d, q) => count(d + 1, Array(q).fill(1));

function* product(ranges, prefix = []) {
  if (prefix.length === ranges.length) {
    yield prefix;
    return;
  }
  for (const v of ranges[prefix.length]) yield* product(ranges, [...prefix, v]);
}

const cut = 7;
const throughNine = start => Array.from({length: cut + 3 - start}, (_, i) => start + i);
const families = [
  {name: 'I', ranges: [2, 2], marks: a => [a]},
  {name: 'II', ranges: [2, 2], marks: a => [a, a]},
  // Coordinates are (a,c,g), so the second marked vertex is a+g+1.
  {name: 'III', ranges: [1, 1, 0], marks: (a, c, g) => [a, a + g + 1]},
];

export function verify(evaluate = count) {
  function check(n, marks = []) {
    const pair = evaluate(n, marks);
    assert.deepEqual(pair, count(n, marks));
    assert(pair[0] > 0n);
    return pair;
  }
  const exceptions = [];
  const equalities = [];
  for (const {name, ranges, marks} of families) {
    let diagonal = 0, mixed = 0, minMixed;
    const blocks = new Map();
    for (const u of product(ranges.map(throughNine))) {
      const [a, c, g] = u;
      if (a === 1 && c === 1) continue;
      const d = a + c + (u.length === 3 ? g + 1 : 0);
      const positions = marks(...u);
      const F = check(d + 1, positions);
      const G = name === 'I' ? check(d + 1, [1]) : shift(check(d - 1));
      const w = W(F, G);
      diagonal++;
      if (w === 0n) equalities.push([name, u]);
      if (w < 0n) {
        exceptions.push([name, u]);
        assert.equal(d, 8);
        assert.equal(positions.length, 2);
        assert(W(F, check(d + 1, [1, 1])) > 0n);
      }
      const key = u.map(i => Math.min(i, cut)).join(',');
      if (!blocks.has(key)) blocks.set(key, []);
      const block = blocks.get(key);
      // Each unordered pair of distinct rows in this block occurs once.
      for (const {v, f, h} of block) {
        const k = BigInt(u.filter((x, i) => x !== v[i]).length);
        const margin = W(F, h) + W(f, G) - k * abs(F[0] * h[0] - f[0] * G[0]);
        assert(margin > 0n, JSON.stringify({name, u, v}));
        if (minMixed === undefined || margin < minMixed) minMixed = margin;
        mixed++;
      }
      block.push({v: u, f: F, h: G});
    }
    console.log(`${name}: diagonal=${diagonal}, mixed=${mixed}, least mixed margin=${minMixed}`);
  }
  assert.deepEqual(equalities, [['II', [3, 3]], ['III', [1, 3, 1]], ['III', [3, 1, 1]]]);
  assert.deepEqual(exceptions, [['II', [4, 4]], ['III', [1, 4, 2]], ['III', [4, 1, 2]]]);
  console.log('Three ties at d=6. All three exceptions at d=8 lie strictly above the two-leaf broom.');
  let triples = 0;
  for (let i = 1; i <= 7; i++) for (let j = i; j <= 7; j++) for (let k = j; k <= 7; k++) {
    if (![i, j, k].some(x => 2 <= x && x <= 6)) continue;
    assert(W(check(9, [i, j, k]), limit(8)) >= 0n);
    triples++;
  }
  assert.equal(triples, 80);
  assert.deepEqual(broom(8, 2), [19n, 70n]);
  console.log('All 80 triples at d=8 pass. Certificate verified.');
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) verify();
