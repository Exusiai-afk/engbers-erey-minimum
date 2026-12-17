# Lean 4 verification of the tricyclic extrema

[中文说明](#中文说明) · [Research note](../cycles.md) · [Main theorem](Extrema/Values.lean) · [Axiom audit](Audit.lean)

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

### Further checked statements

* [Minimum.lean](Extrema/Minimum.lean) proves the lower bound for all ranks $k\ge2$ and gives witnesses when $n\ge k+2$. For $k=3$ and $n\ge5$, `tri_min` identifies equality with `Book G`. Two adjacent centres cover every edge and their neighbourhoods outside the centres are nested.
* [Upper.lean](Extrema/Upper.lean) proves the switch inequality and the even upper bound for $t>k$. [Even.lean](Extrema/Even.lean) proves equality holds exactly when the number of maximal matchings is $(t-k)$ times the number of perfect matchings. It also proves that equality forces sizes $t$ or $t-1$ and equality in every row of the switch count.
* [Second.lean](Extrema/Second.lean) proves that both rank-three constructions in §4 attain the bound. The common vertex of the bridges can be on a square from order 12 or on a separate matched pair from order 14.
* [Odd.lean](Extrema/Odd.lean) proves the independent-triple criterion of §5 for every odd order, using [an augmentation lemma](Extrema/Augment.lean).

**Scope limits.** The proof does not classify all even maximizers up to isomorphism, including uniqueness in the small cases. The minimum uses a structural predicate rather than a separate isomorphism theorem. The full variable-rank sharpness and classification claims in Theorem 2 and the independent tree appendix are outside this development. Lean checks the specified statements. Novelty and the match between the definitions and the intended research question still need independent review.

## Reproduce

Use the version in [lean-toolchain](lean-toolchain) and Git. The [manifest](lake-manifest.json) pins mathlib and its dependencies. The commands below run from the repository root. The first run downloads dependencies and the selected mathlib cache. Lake precompiles [SmallSearch.lean](SmallSearch.lean) with the toolchain's C compiler.

```sh
cd lean
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Matching Mathlib.Data.Finset.Powerset Mathlib.Algebra.BigOperators.Field Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum
lake --wfail build
lake env lean -M 5000 Audit.lean
```

[Audit.lean](Audit.lean) prints the main types and dependencies. It fails on an unexpected axiom, including `sorryAx`. The two allowances are explicit.

* For the general results, all explicit witnesses, the soundness of the search and the order-six maximum, only `propext`, `Classical.choice` and `Quot.sound` are allowed.
* For `tri_eight_max`, `tri_ten_max` and their combined corollary `tri_extrema`, the audit additionally permits `Lean.ofReduceBool` and `Lean.trustCompiler`. These come from precisely two uses of `native_decide` in [SixEight.lean](Extrema/SixEight.lean) and [TenCheck.lean](Extrema/TenCheck.lean).

To build the general results without the two compiled checks, run `lake --wfail build Extrema.Tricyclic Extrema.Odd Extrema.Even Extrema.Second Extrema.Cover`. None of the Lean theorems use an output file or a numerical assertion from the JavaScript searches.

## How the proofs differ from the note

### A direct weighted count

[Region.lean](Extrema/Region.lean) gives an alternative to §3.2. Fix a perfect matching $P$. View its edges as contracted vertices. For a nonmatching edge $e$ the switch replaces the two matched edges incident to it by $e$. Give it weight $w=1/r$ if the result is maximal and has $r$ predecessors over all perfect matchings. Give it zero otherwise. For $S\subseteq P$ score each internal nonmatching edge by $1+w$.

Take a largest nonempty $S$ with score at least $2(|S|-1)$. Singletons qualify. An outside pair with two edges to $S$ can be added immediately. Otherwise every outside pair has at most one edge to $S$. If $S$ is proper, take a minimum-weight crossing edge into a pair $B$. Its switch is valid because an opposite edge would give a second crossing into $B$.

Let $D$ consist of the other outside pairs linked to both $B$ and $S$. [Reconstruction](Extrema/Inverse.lean) and [the one-edge condition](Extrema/Boundary.lean) give $r\le1+|D|$. Adding $B$ and $D$ increases the score by at least $1+w+|D|(2+w)\ge2(1+|D|)$. This contradicts maximality of $S$. Thus the full score is at least $2(t-1)$. Subtracting $t-1+k$ nonmatching edges gives the row bound. Summing over $P$ counts each obtainable switch result once.

### A finite proof without isomorphism pruning

For orders 6, 8 and 10 a graph without a perfect matching already has mean at most $t-1$. Otherwise grow a tree through a perfect matching, one pair at a time. Number the new pair $2i,2i+1$ and connect $2i$ to a previously numbered vertex. Exactly three additional edges remain. [GrowTree.lean](Extrema/GrowTree.lean), [Extra.lean](Extrema/Extra.lean) and [Cover.lean](Extrema/Cover.lean) prove coverage of every input, including arbitrary original vertex labels.

| Order | Tree lists | Triples per list | Tests including duplicates |
|---|---:|---:|---:|
| 6 | 8 | 120 | 960 |
| 8 | 48 | 1,330 | 63,840 |
| 10 | 384 | 7,140 | 2,741,760 |

[ScanProof.lean](Extrema/ScanProof.lean) establishes that the bit-mask search counts precisely the maximal matchings and their total size. It compares the mean by integer cross-multiplication. Attainment is checked separately in [Bases.lean](Extrema/Bases.lean) with the kernel and [a second verified enumeration](Extrema/Eval.lean).

## 中文说明

[总定理 `tri_extrema`](Extrema/Values.lean) 证明了三圈图在每个 $n\ge4$ 时的最小值和最大值，并证明两端都有图能取到。定义见 [Basic.lean](Extrema/Basic.lean) 和 [Tricyclic.lean](Extrema/Tricyclic.lean)。其中“极大”指无法再添加一条边，每种匹配在平均数里只算一次。

复验时，在仓库根目录依次运行上方 [Reproduce](#reproduce) 中的命令。审计脚本会打印定理及其所用公理，并在出现意外公理时失败。8 阶和 10 阶的上界需要额外信任 Lean 编译器。6 阶上界、所有具体例子、一般公式、搜索覆盖性与计数正确性均只用三项标准公理。

形式化证明对文稿第 3.2 节采用了不同的加权计数论证。小阶搜索也独立于两个 JavaScript 程序。它先证明没有完美匹配的图必然达不到目标，再证明其余每张图都能由一棵含完美匹配的生成树补三条边得到。

已验证最小值的结构条件、奇数阶最大值的判据、偶数阶的一项计数判据，以及文稿中两类大偶数阶取等构造。尚未形式化偶数阶取等图的完整同构分类、小阶最大值图的唯一性、定理 2 的全部推广及独立的树问题附录。形式化验证无法判定成果是否首创。
