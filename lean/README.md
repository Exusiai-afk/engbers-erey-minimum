# Lean 4 verification of the tricyclic extrema

[中文说明](#中文说明) · [Research note](../cycles.md) · [Extremal values](Extrema/Values.lean) · [Even maximizers](Extrema/Classification.lean) · [Axiom audit](Audit.lean)

## What is proved

[Extrema.tri_extrema](Extrema/Values.lean) covers the **entire numerical table of Theorem 1**. For every integer $n\ge4$ it proves both bounds for every graph satisfying `Tri G n`, and the existence of graphs attaining each bound.

| Order | Minimum | Maximum | Upper bound proof |
|---|---|---|---|
| 4 | 2 | 2 | `tri_four` |
| Odd $n\ge5$ | $2-1/(3n-8)$ | $(n-1)/2$ | `tri_odd_max` |
| 6 | $2-1/(3n-8)$ | $8/3$ | `tri_six_max` |
| 8 | $2-1/(3n-8)$ | $38/11$ | `tri_eight_max` (compiled check) |
| 10 | $2-1/(3n-8)$ | $35/8$ | `tri_ten_max` (compiled check) |
| Even $n=2t\ge12$ | $2-1/(3n-8)$ | $t-1+1/(t-3)$ | `tri_even_max` |

Read [Basic.lean](Extrema/Basic.lean) and [Tricyclic.lean](Extrema/Tricyclic.lean) first to check the translation. A graph is a finite set of two-element vertex sets. Its vertices are the endpoints of its edges. This convention captures connected graphs of order at least two. Connectivity means every proper nonempty subset of vertices has a crossing edge. `Tri G n` also requires exactly $n$ vertices and $n+2$ edges. The bounds apply to arbitrary vertex labels in `Type` with decidable equality. Witnesses use natural-number labels.

`maximal_iff` proves that blocking every edge is equivalent to inclusion-maximality of a matching. `family` counts each such matching once, `family_pos` proves its cardinality is positive, and `mean` is the rational sum of sizes divided by this cardinality.

### All even maximizers up to isomorphism

[Extrema.tri_even_best](Extrema/Classification.lean) proves that a tricyclic graph $G$ on $2t$ vertices, $t\ge2$, has mean at least that of **every** tricyclic graph of that order if and only if `EvenShape G t` holds. The comparison ranges over arbitrary vertex labels. The companion theorem `tri_even_classification` uses equality with the numerical maximum.

[CopyOf G H](Extrema/Rename.lean) asks for a map on labels, injective on the vertices of $H$, whose image of the entire edge set of $H$ equals the edge set of $G$. Taking the union of endpoints proves surjectivity on vertices. The same file proves invariance of the mean under relabelling.

| Order | Number of types | Canonical models |
|---|---:|---|
| 4, 6, 8, 10 | 1 each | [four, six, eight, ten](Extrema/Bases.lean), respectively |
| 12 | 1 | [twelve](Extrema/Bases.lean) |
| Even $2t\ge14$ | 2 | [twelve](Extrema/Bases.lean) with $t-6$ arms, [fourteen](Extrema/Second.lean) with $t-7$ arms |

An arm adds two fresh vertices and a path of length two from vertex 0. Equivalently, start with three disjoint squares and $t-6$ disjoint single edges. For $t\ge6$, choose one vertex on a square or, if available, on a single edge. Join it to one vertex in every other piece. [models_distinct](Extrema/Distinct.lean) separates the two types for $t\ge7$ by degree. The square-centred graph has a vertex of degree $t-2$, whereas every vertex of the other graph has degree at most $t-3$.

### Further checked statements

* [Minimum.lean](Extrema/Minimum.lean) proves the lower bound for all ranks $k\ge2$ and gives witnesses when $n\ge k+2$. For $k=3$ and $n\ge5$, `tri_min` identifies equality with `Book G`. Two adjacent centres cover every edge and their neighbourhoods outside the centres are nested.
* [Upper.lean](Extrema/Upper.lean) proves the switch inequality and the even upper bound for $t>k$. [Even.lean](Extrema/Even.lean) proves equality holds exactly when the number of maximal matchings is $(t-k)$ times the number of perfect matchings. It also proves that equality forces sizes $t$ or $t-1$ and equality in every row of the switch count.
* [Second.lean](Extrema/Second.lean) proves that both rank-three constructions in §4 attain the bound. The common vertex of the bridges can be on a square from order 12 or on a separate matched pair from order 14.
* [Odd.lean](Extrema/Odd.lean) proves the independent-triple criterion of §5 for every odd order, using [an augmentation lemma](Extrema/Augment.lean).

**Scope limits.** The minimum is stated through a structural predicate. A separate isomorphism theorem for minimizers is outside this development. The full variable-rank sharpness and classification claims in Theorem 2 and the independent tree appendix are outside this development. Lean checks the specified statements. Novelty and the match between the definitions and the intended research question still need independent review.

## Reproduce

Use the version in [lean-toolchain](lean-toolchain) and Git. The [manifest](lake-manifest.json) pins mathlib and its dependencies. The commands below run from the repository root. The first run downloads dependencies and the selected mathlib cache. Lake precompiles [SmallSearch.lean](SmallSearch.lean) and [TieSearch.lean](TieSearch.lean) with the toolchain's C compiler.

```sh
cd lean
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Matching Mathlib.Data.Finset.Powerset Mathlib.Algebra.BigOperators.Field Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum
lake --wfail build
lake env lean -M 5000 Audit.lean
```

[Audit.lean](Audit.lean) prints the main types and dependencies. It fails on an unexpected axiom, including `sorryAx`. The two allowances are explicit.

* For the general results, all explicit witnesses, the soundness of both searches, all large-order classification results and the classifications at orders 4 and 6, only `propext`, `Classical.choice` and `Quot.sound` are allowed.
* At orders 8 and 10 the upper bounds and uniqueness proofs use `native_decide`. See [SixEight.lean](Extrema/SixEight.lean), [TenCheck.lean](Extrema/TenCheck.lean) and [TieChecks.lean](Extrema/TieChecks.lean). The audit permits `Lean.ofReduceBool` and `Lean.trustCompiler` in the corresponding results and their combined corollaries `tri_extrema`, `tri_even_classification` and `tri_even_best`.

To build the general results without the compiled finite checks, run `lake --wfail build Extrema.Distinct Extrema.Odd Extrema.Cover Extrema.TieProof`. None of the Lean theorems use an output file or a numerical assertion from the JavaScript searches.

## How the proofs differ from the note

### A direct weighted count

[Region.lean](Extrema/Region.lean) gives an alternative to §3.2. Fix a perfect matching $P$. View its edges as contracted vertices. For a nonmatching edge $e$ the switch replaces the two matched edges incident to it by $e$. Give it weight $w=1/r$ if the result is maximal and has $r$ predecessors over all perfect matchings. Give it zero otherwise. For $S\subseteq P$ score each internal nonmatching edge by $1+w$.

Take a largest nonempty $S$ with score at least $2(|S|-1)$. Singletons qualify. An outside pair with two edges to $S$ can be added immediately. Otherwise every outside pair has at most one edge to $S$. If $S$ is proper, take a minimum-weight crossing edge into a pair $B$. Its switch is valid because an opposite edge would give a second crossing into $B$.

Let $D$ consist of the other outside pairs linked to both $B$ and $S$. [Reconstruction](Extrema/Inverse.lean) and [the one-edge condition](Extrema/Boundary.lean) give $r\le1+|D|$. Adding $B$ and $D$ increases the score by at least $1+w+|D|(2+w)\ge2(1+|D|)$. This contradicts maximality of $S$. Thus the full score is at least $2(t-1)$. Subtracting $t-1+k$ nonmatching edges gives the row bound. Summing over $P$ counts each obtainable switch result once.

### Why equality forces the two constructions

1. [Tight.lean](Extrema/Tight.lean) propagates any local surplus to the full row. At equality every nonempty $S$ therefore has score at most $2(|S|-1)$.
2. [Fan.lean](Extrema/Fan.lean) and [Bridge.lean](Extrema/Bridge.lean) show that every positive-weight link has weight one and is the only edge across an even cut. Take a largest qualifying region separating its ends. A second link to the far endpoint would force weight zero. Two links to any other outside pair would enlarge the region. The preceding growth argument is strict when $D$ is nonempty, so every remaining crossing would have weight at least one and would also enlarge the region. The unique crossing cannot lie in any perfect matching by parity.
3. [Hub.lean](Extrema/Hub.lean) proves that every maximal matching of size $t-1$ is a switch result. Two disjoint even-cut bridges would extend to a maximal matching, yet neither a perfect matching nor a single switch can contain both. A cut through one of these bridges then gives a common endpoint for all of them.
4. [Square.lean](Extrema/Square.lean) and [Spare.lean](Extrema/Spare.lean) identify the six remaining nonmatching edges. Each has an opposite partner. Rotating a perfect matching on a square rules out two squares sharing a matched pair. The six edges themselves form a matching.
5. [Pieces.lean](Extrema/Pieces.lean), [Layout.lean](Extrema/Layout.lean) and [Large.lean](Extrema/Large.lean) build the relabelling. Place the piece containing the common endpoint first, then the remaining squares, then the remaining single edges. The embedded model and $G$ have equal edge counts, so the embedding exhausts $G$.

### A finite proof without isomorphism pruning

For orders 6, 8 and 10 a graph without a perfect matching already has mean at most $t-1$. Otherwise grow a tree through a perfect matching, one pair at a time. Number the new pair $2i,2i+1$ and connect $2i$ to a previously numbered vertex. Exactly three additional edges remain. [GrowTree.lean](Extrema/GrowTree.lean), [Extra.lean](Extrema/Extra.lean) and [Cover.lean](Extrema/Cover.lean) prove coverage of every input, including arbitrary original vertex labels.

| Order | Tree lists | Triples per list | Tests including duplicates |
|---|---:|---:|---:|
| 6 | 8 | 120 | 960 |
| 8 | 48 | 1,330 | 63,840 |
| 10 | 384 | 7,140 | 2,741,760 |

[ScanProof.lean](Extrema/ScanProof.lean) establishes that the bit-mask search counts precisely the maximal matchings and their total size. It compares the mean by integer cross-multiplication. Attainment is checked separately in [Bases.lean](Extrema/Bases.lean) with the kernel and [a second verified enumeration](Extrema/Eval.lean).

For uniqueness, [TieSearch.lean](TieSearch.lean) tries to label the canonical model whenever a candidate does not fall strictly below the target. An accepted certificate assigns distinct labels and maps every model edge to a candidate edge. [TieProof.lean](Extrema/TieProof.lean) uses equality of the edge counts to turn this into an isomorphism. If the heuristic fails to find such a witness the entire check fails. [SmallClass.lean](Extrema/SmallClass.lean) combines the certificates with the exhaustive coverage proof.

## 中文说明

[总定理 `tri_extrema`](Extrema/Values.lean) 证明了三圈图在每个 $n\ge4$ 时的最小值和最大值，并证明两端都有图能取到。定义见 [Basic.lean](Extrema/Basic.lean) 和 [Tricyclic.lean](Extrema/Tricyclic.lean)。其中“极大”指无法再添加一条边，每种匹配在平均数里只算一次。

复验时，在仓库根目录依次运行上方 [Reproduce](#reproduce) 中的命令。审计脚本会打印定理及其所用公理，并在出现意外公理时失败。8 阶和 10 阶的上界与唯一性计算需要额外信任 Lean 编译器。4、6 阶及所有不小于 12 的偶数阶分类、搜索覆盖性和同构证书的正确性只用三项标准公理。

形式化证明对文稿第 3.2 节采用了不同的加权计数论证。小阶搜索也独立于两个 JavaScript 程序。它先证明没有完美匹配的图必然达不到目标，再证明其余每张图都能由一棵含完美匹配的生成树补三条边得到。

[偶数阶完整分类定理](Extrema/Classification.lean)直接比较同阶的所有三圈图。允许给顶点重新编号后，4、6、8、10、12 阶各有一种最大值图，从 14 阶起每个偶数阶恰有两种。8 阶和 10 阶的搜索会为每个取等候选给出具体的编号对应，再逐条检查边。大偶数阶的证明从取等条件推出所有连接边共用一个顶点，并构造到标准图的同构。

定理 2 关于一般圈秩的全部推广和独立的树问题附录仍未完整形式化。形式化验证无法判定成果是否首创。
