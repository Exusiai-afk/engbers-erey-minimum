# 三圈图中极大匹配的平均大小

**Extremal means of maximal matchings in tricyclic graphs**

[中文证明](cycles.zh-CN.md) · [English proof](cycles.md) · [Lean 4 验证](lean/README.md) · [穷举程序](tricyclic.mjs) · [独立核验](recheck.mjs)

2026-12-17 · OpenAI Codex 生成的研究笔记 · 候选证明，尚未经过同行评审

**Lean 4 验证**　[极值定理](lean/Extrema/Values.lean)覆盖所有 $n\ge4$ 的最小值、最大值及两端的可达性。[偶数阶分类定理](lean/Extrema/Classification.lean)给出了所有最大值图，允许顶点重新编号。8 阶和 10 阶的上界与唯一性计算使用 `native_decide`，额外信任 Lean 编译器。详见[验证范围与复现方法](lean/README.md)。

## 问题

想象一张由点和线组成的网络。选一些互不共端点的边，直到再也加不进任何一条，就得到一个**极大匹配**。把所有这样的匹配列出来，每个只算一次，平均会选中多少条边？

这里固定 $n$ 个顶点和 $n+2$ 条边，只考虑连通简单图。这类图称为三圈图。我们要找出上述平均数在这类图中能有多小、多大，以及哪些图能取到极值。

## 结论

除四阶只有完全图、平均值为 2 外，**最小值**为

$$
2-\frac{1}{3n-8}.
$$

取一条公共边，在它上面拼三个三角形，再把剩余叶子全部接在公共边的同一端。这是唯一的最小值图，允许顶点重新编号。

| 顶点数 | 最大值 |
|---|---:|
| $n=4$ | $2$ |
| 奇数 $n\ge5$ | $(n-1)/2$ |
| $n=6$ | $8/3$ |
| $n=8$ | $38/11$ |
| $n=10$ | $35/8$ |
| 偶数 $n=2t\ge12$ | $t-1+1/(t-3)$ |

例如，12 个顶点时，把三个互不相交的正方形放在一起。从第一个正方形的同一个顶点出发，分别连一条边到另两个正方形。这个图有 8 个大小为 6 的极大匹配，另有 16 个大小为 5 的极大匹配，平均为 $16/3$，达到最大值。

**哪些偶数阶图能达到最大值？** 4、6、8、10、12 阶各有一种，具体边集见[第 6 节](cycles.zh-CN.md)和上面的 12 阶例子。偶数 $n=2t\ge14$ 时恰有两种。先取三个四边形和 $t-6$ 条单边，各块互不相交。选一个顶点，从它向每个其他块各连一条边。这个顶点可以选在四边形上，也可以选在单边上。两种图的最大度分别为 $t-2$ 和 $t-3$。

[证明](cycles.zh-CN.md)还给出更高圈秩下的若干精确结果与取等条件。主要技巧是把完美匹配中的边收缩成点，分析短圈如何导致同一匹配被重复计数。一般公式依靠数学证明，小偶数阶的最大值依靠有限穷举。

## Research scope

The [Lean 4 development](lean/README.md) proves every numerical entry of Theorem 1, including attainment, and [classifies all even-order tricyclic maximizers up to isomorphism](lean/Extrema/Classification.lean). There is one type at each even order from 4 through 12 and exactly two at each larger even order. The upper bounds and uniqueness proofs at orders 8 and 10 use compiled Boolean evaluation.

For connected simple graphs with cycle rank three, the [note](cycles.md) gives the minimum and maximum of the uniform mean size of a maximal matching at every feasible order. It identifies the minimizers and even-order maximizers and gives a recognition criterion for odd-order maximizers.

At arbitrary rank $k\ge2$ it also gives the minimum for $n\ge k+2$, the maximum for odd $n\ge k+2$, and the maximum for even $n\ge4k$. The full higher-rank problem beyond these ranges remains open here.

The starting point is [Engbers and Erey (2023)](https://doi.org/10.1016/j.dam.2023.08.022). See Question 2 in Kai Zhang's papers on the [bicyclic minimum](https://arxiv.org/pdf/2604.28033#page=2) and the [bicyclic maximum](https://arxiv.org/pdf/2608.06818#page=2). The upper-bound argument builds on the latter paper's matching switches. A search of research papers and public repositories on 17 December 2026 did not locate an earlier complete tricyclic answer. This is an AI-generated proposed proof. Priority and correctness await independent assessment.

## Reproduction of the independent searches / 复现独立计算

Use Node.js 24.14.0, the version tested here. No packages or network access are needed.

~~~sh
node tricyclic.mjs
node recheck.mjs
node recheck.mjs --through-12
~~~

* The first program adds three edges to every tree type on 4, 6, 8 and 10 vertices, then enumerates matchings directly. It checks the table and the maximizing graphs.
* The second generates graphs by local extensions and counts perfect matchings after deleting each independent set. It checks all 11,243 tricyclic types on 4 through 10 vertices.
* The optional longer run covers 175,459 tricyclic types through order 12. At order 12 it finds a unique maximizing type with total size 128 over 24 maximal matchings.

Both computations use integer comparisons. Section 6 explains why the enumerations cover all required graphs. These programs check the finite cases and examples. They do not formally verify the general proof.

## 树问题附录 / Separate tree note

[中文](proof.zh-CN.md) · [English](proof.md) · [Certificate](verify.mjs) · [Cross-check](crosscheck.mjs)

附录讨论固定阶数和直径的树，给出一种只需有限次整数比较的证明。同一树猜想已有[更早的公开候选证明](https://github.com/FlareZ123/sniper/issues/4527)，此处不主张首证。这部分与三圈图定理相互独立。

The appendix gives a finite recurrence test for the tree minimum conjecture restated by [Sui and Li (2025)](https://doi.org/10.1016/j.dam.2025.08.016). An earlier public solution was reported on 10 December 2026 in [FlareZ123/sniper #4527](https://github.com/FlareZ123/sniper/issues/4527). No priority is claimed for the tree theorem.

~~~sh
node verify.mjs
node crosscheck.mjs
~~~

The second command recomputes the certificate by edge enumeration and tests 5,152 nonisomorphic trees of order at most 14 in the conjecture's domain.
