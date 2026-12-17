// Second enumeration, independent of tricyclic.mjs. Node.js, no packages.
// Graphs are adjacency bit masks. Add --through-12 for the first even order
// covered by the sharp general upper bound at rank three.
import assert from 'node:assert/strict';
const limit = process.argv.includes('--through-12') ? 12 : 10;
const bits = Array.from({length: 1 << limit}, (_, i) =>
  Array.from({length: limit}, (_, j) => j).filter(j => i & (1 << j)));
const pop = x => bits[x].length;

function join(g, a, b) {
  g[a] |= 1 << b;
  g[b] |= 1 << a;
}

// Isomorphism-invariant sorting key only. Resolve all ties by exact search.
function labels(g) {
  let color = g.map(pop);
  for (let r = 0; r < 3; r++) {
    color = g.map((mask, i) => {
      let x = 0;
      for (const j of bits[mask]) x += Math.imul(color[j] + 1, color[j] + 13);
      return (x + Math.imul(65537, color[i])) | 0;
    });
  }
  return color;
}

function same(g, h, cg, ch) {
  function search(mapped, used) {
    if (mapped.length === g.length) return true;
    const i = mapped.length;
    for (let j = 0; j < g.length; j++) {
      if ((used & (1 << j)) || cg[i] !== ch[j]) continue;
      if (mapped.every((w, v) => ((g[i] >> v) & 1) === ((h[j] >> w) & 1))) {
        if (search([...mapped, j], used | (1 << j))) return true;
      }
    }
    return false;
  }
  return search([], 0);
}

// A connected graph of rank <=3 and order n>=5 has average degree <=2+4/n<3.
// Remove a leaf, suppress a degree-two vertex with nonadjacent neighbors,
// or delete a degree-two vertex on a triangle. Reverse all three operations.
// On at most four vertices the only missed minimum-degree-three case is K4.
function generate(previous, n) {
  const groups = Array.from({length: 4}, () => new Map());
  function save(k, g) {
    const c = labels(g);
    const key = c.slice().sort().join(',');
    if (!groups[k].has(key)) groups[k].set(key, []);
    const bin = groups[k].get(key);
    if (!bin.some(([h, d]) => same(g, h, c, d))) bin.push([g, c]);
  }
  if (n === 4) save(3, [14, 13, 11, 7]);
  previous.forEach((list, k) => {
    for (const h of list) for (let a = 0; a < n - 1; a++) {
      const leaf = [...h, 0];
      join(leaf, n - 1, a);
      save(k, leaf);
      for (const b of bits[h[a]]) if (a < b) {
        const g = [...leaf];
        join(g, n - 1, b);
        if (k < 3) save(k + 1, [...g]);
        g[a] ^= 1 << b;
        g[b] ^= 1 << a;
        save(k, g);
      }
    }
  });
  return groups.map(map => Array.from(map.values()).flat().map(([g]) => g));
}

// A maximal matching is a perfect matching of the complement of an
// independent vertex set. Count these via the first-vertex recurrence.
function stats(g) {
  const full = (1 << g.length) - 1;
  const memo = [1];
  function perfect(s) {
    if (memo[s] !== undefined) return memo[s];
    const v = bits[s][0], rest = s ^ (1 << v);
    let value = 0;
    for (const u of bits[g[v] & rest]) value += perfect(rest ^ (1 << u));
    return memo[s] = value;
  }
  let m = 0, sum = 0;
  for (let s = 0; s <= full; s++) {
    const used = full ^ s;
    if (pop(used) % 2 || bits[s].some(v => s & g[v])) continue;
    const ways = perfect(used);
    m += ways;
    sum += ways * (pop(used) / 2);
  }
  return [sum, m];
}

function example(n, k) {
  const graph = Array(n).fill(0);
  join(graph, 0, 1);
  for (let i = 2; i < n; i++) {
    join(graph, 0, i);
    if (i < k + 2) join(graph, 1, i);
  }
  return graph;
}

const small = {4:[2,1], 6:[8,3], 8:[38,11], 10:[35,8]};
let lists = [[[0]], [], [], []];
for (let n = 2; n <= limit; n++) {
  lists = generate(lists, n);
  lists.forEach((graphs, k) => {
    if (graphs.length === 0) return;
    let top = -1, den = 1, winners = 0, minima = 0;
    for (const g of graphs) {
      const [s, m] = stats(g);
      if (k >= 2 && n >= k + 2) {
        const D = 1 + k * (n - 3);
        assert(s * D >= m * (2 * D - 1));
        if (s * D === m * (2 * D - 1)) {
          minima++;
          const h = example(n, k);
          assert(same(g, h, labels(g), labels(h)));
        }
      }
      const cmp = s * den - m * top;
      if (cmp > 0) { top = s; den = m; winners = 0; }
      if (cmp >= 0) winners++;
    }
    if (k >= 2 && n >= k + 2) assert.equal(minima, 1);
    if (n % 2) assert.equal(2 * top, den * (n - 1));
    else if (n >= 4 * k) {
      const t = n / 2;
      assert.equal(top * (t - k), den * ((t - 1) * (t - k) + 1));
    }
    if (k === 3) {
      if (n === 12) assert.equal(winners, 1);
      if (small[n]) {
        const [p, q] = small[n];
        assert.equal(top * q, den * p);
        assert.equal(winners, 1);
      }
      console.log(`n=${n}: ${graphs.length} tricyclic types, max ${top}/${den}, ${winners} maximizing types`);
    }
  });
}
