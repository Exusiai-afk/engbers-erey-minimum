// Exact finite part of the tricyclic theorem. No external dependencies.
import assert from 'node:assert/strict';

function adjacency(n, edges) {
  const g = Array(n).fill(0);
  for (const [a,b] of edges) {
    g[a] |= 1 << b;
    g[b] |= 1 << a;
  }
  return g;
}

function treeCode(n, edges) {
  const g = adjacency(n, edges);
  function rooted(v, p) {
    const children = [];
    for (let u = 0; u < n; u++) {
      if (u !== p && (g[v] & (1 << u))) children.push(rooted(u, v));
    }
    return '(' + children.sort().join('') + ')';
  }
  return g.map((_, v) => rooted(v, -1)).sort()[0];
}

function trees(n) {
  let list = [[]];
  for (let v = 1; v < n; v++) {
    const next = new Map();
    for (const edges of list) for (let a = 0; a < v; a++) {
      const ext = [...edges, [a, v]];
      next.set(treeCode(v + 1, ext), ext);
    }
    list = [...next.values()];
  }
  return list;
}

// For the tiny inputs here even the number of ALL edge subsets is <= 4096.
// All counts, sums and cross-products in the comparisons are exact integers.
function stats(masks) {
  let count = 0, sum = 0;
  function extend(first, used, size) {
    let maximal = true;
    for (let j = 0; j < masks.length; j++) {
      const edge = masks[j];
      if (used & edge) continue;
      maximal = false;
      if (j >= first) extend(j + 1, used | edge, size + 1);
    }
    if (maximal) {
      count++;
      sum += size;
    }
  }
  extend(0, 0, 0);
  return [sum, count];
}

// Exact isomorphism by backtracking over degree-preserving bijections.
function isomorphic(n, edges, other) {
  const g = adjacency(n, edges), h = adjacency(n, other);
  const degree = mask => mask.toString(2).split('1').length - 1;
  const dg = g.map(degree), dh = h.map(degree);
  const order = Array.from({length: n}, (_, i) => i).sort((a,b) => dg[b] - dg[a]);
  const image = [];
  function place(i, used) {
    if (i === n) return true;
    const v = order[i];
    for (let w = 0; w < n; w++) {
      if ((used & (1 << w)) || dg[v] !== dh[w]) continue;
      let ok = true;
      for (let j = 0; j < i; j++) {
        const u = order[j];
        if (((g[v] >> u) & 1) !== ((h[w] >> image[u]) & 1)) ok = false;
      }
      if (!ok) continue;
      image[v] = w;
      if (place(i + 1, used | (1 << w))) return true;
    }
    return false;
  }
  return place(0, 0);
}

const mask = ([u,v]) => (1 << u) | (1 << v);
// Regression checks against the table in section 6 of cycles.md.
const cycle = (...vs) => vs.map((v, i) => [v, vs[(i + 1) % vs.length]]);
const table = {
  4: [2, 6, 3, [...cycle(0,1,2,3), [0,2], [1,3]]],
  6: [720, 16, 6, [...cycle(0,1,2,3,4,5), [1,4], [0,3]]],
  8: [30590, 38, 11, [...cycle(0,1,2,3,4,5,6,7), [1,4], [0,5]]],
  10: [756840, 70, 16, [...cycle(0,1,2,3), ...cycle(4,5,6,7,8,9), [3,4], [4,7]]],
};
for (const n of [4, 6, 8, 10]) {
  const bases = trees(n);
  let num = -1, den = 1, tested = 0, best = [];
  for (const edges of bases) {
    const masks = edges.map(mask);
    const missing = [];
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      if (!masks.includes(mask([i,j]))) missing.push([i,j]);
    }
    const add = missing.map(mask);
    for (let i = 0; i < add.length; i++) for (let j = 0; j < i; j++) for (let k = 0; k < j; k++) {
      tested++;
      const [s, m] = stats([...masks, add[i], add[j], add[k]]);
      const b = 1 + 3 * (n - 3);
      if (n >= 5) assert(s * b >= (2 * b - 1) * m);
      const cmp = s * den - num * m;
      if (cmp < 0) continue;
      if (cmp > 0) {
        num = s;
        den = m;
        best = [];
      }
      const graph = [...edges, missing[i], missing[j], missing[k]];
      if (!best.some(h => isomorphic(n, graph, h))) best.push(graph);
    }
  }
  const [total, sum, count, winner] = table[n];
  assert.deepEqual([tested, num, den, best.length], [total, sum, count, 1]);
  assert(isomorphic(n, best[0], winner));
  console.log(`n=${n} trees=${bases.length} tested=${tested} maximum=${num}/${den} types=${best.length}`);
  for (const h of best) console.log(h.map(([u,v]) => `${u}-${v}`).join(' '));
}
