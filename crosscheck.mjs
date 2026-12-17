// Independent edge enumeration for the finite certificate, plus a small-tree
// experiment. Neither the tree experiment nor its upper cutoff is a proof step.
import assert from 'node:assert/strict';
import {verify} from './verify.mjs';

function caterpillar(n, marks) {
  const edges = Array.from({length: n - 1}, (_, i) => [i, i + 1]);
  marks.forEach((v, i) => edges.push([v, n + i]));
  return edges;
}

// Each matching corresponds to a subset of edges with disjoint endpoint masks.
// It is maximal iff every edge intersects the covered vertices.
function enumerate(edges) {
  const masks = edges.map(([a, b]) => {
    assert(a >= 0 && b >= 0 && a < 31 && b < 31 && a !== b);
    return (1 << a) | (1 << b);
  });
  let m = 0n, s = 0n;
  function search(first, covered, size) {
    for (let j = first; j < masks.length; j++) {
      if (!(masks[j] & covered)) search(j + 1, covered | masks[j], size + 1);
    }
    for (const e of masks) if (!(covered & e)) return;
    m++;
    s += BigInt(size);
  }
  search(0, 0, 0);
  return [m, s];
}

verify((n, marks) => enumerate(caterpillar(n, marks)));
console.log('Edge enumeration agrees with the spine recursion.');

// A rooted tree is encoded by the sorted multiset of the codes of its branches.
// Taking the minimum over roots removes the choice of root.
function describe(edges) {
  const graph = Array.from({length: edges.length + 1}, () => []);
  for (const [a, b] of edges) {
    graph[a].push(b);
    graph[b].push(a);
  }
  let diameter = 0;
  function code(root, parent, depth) {
    diameter = Math.max(diameter, depth);
    const children = [];
    for (const v of graph[root]) if (v !== parent) children.push(code(v, root, depth + 1));
    return '(' + children.sort().join('') + ')';
  }
  const key = graph.map((_, v) => code(v, -1, 0)).sort()[0];
  return {key, diameter};
}

let trees = new Map([['()', []]]);
let checked = 0;
for (let n = 2; n <= 14; n++) {
  // Every nontrivial tree has a leaf whose deletion gives a smaller tree.
  const next = new Map();
  const brooms = new Map();
  for (const edges of trees.values()) for (let i = 0; i < n - 1; i++) {
    const tree = [...edges, [i, n - 1]];
    const {key, diameter: d} = describe(tree);
    if (next.has(key)) continue;
    next.set(key, tree);
    if (d < 3 || d === 4) continue;
    if (!brooms.has(d)) {
      const broom = caterpillar(d + 1, Array(n - d - 1).fill(1));
      brooms.set(d, [describe(broom).key, ...enumerate(broom)]);
    }
    const [target, count, sum] = brooms.get(d);
    const [m, s] = enumerate(tree);
    const gap = s * count - sum * m;
    assert(key === target ? gap === 0n : gap > 0n, JSON.stringify({n, d, tree}));
    checked++;
  }
  trees = next;
  console.log(`n=${n}: ${trees.size} nonisomorphic trees generated`);
}
console.log(`Minimum and uniqueness checked on ${checked} trees in the theorem's domain.`);
