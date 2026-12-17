# The minimum mean size of a maximal matching in a tree of fixed order and diameter

*AI-generated research note, 17 December 2026. Proposed proof, open for independent review.*

[Overview and references](README.md) · [中文证明](proof.zh-CN.md) · [Finite verification](verify.mjs)

**Priority note.** On 10 December 2026, [FlareZ123/sniper #4527](https://github.com/FlareZ123/sniper/issues/4527) reported a complete proof of this same tree statement. I found that report during a priority check after deriving the argument below. Both approaches use caterpillar monotonicity and a threshold comparison. The distinctive step here is the finite bilinear test in §4, which avoids asymptotic interval estimates. No priority is claimed for the tree theorem. The [main tricyclic result](cycles.md) addresses a different question.

## 1. Statement

All graphs here are finite and simple. A matching is **maximal** if no edge can be added to it. Equivalently, no two uncovered vertices are adjacent. Write

$$
M_T(z)=\sum_{S\text{ maximal matching of }T} z^{|S|},
\qquad \mu(F)=F'(1)/F(1),\qquad m(T)=\mu(M_T).
$$

Thus every maximal matching has equal weight. For products the means add, and for sums they average with weights given by evaluation at one. Isolated vertices have polynomial 1.

**Theorem (Engbers–Erey minimum conjecture).** Let $d=3$ or $d\ge 5$, and $q=n-d-1\ge 0$. Among trees of order $n$ and diameter $d$, the unique minimizer of $m$ up to isomorphism is the broom $B_{d,q}$. Start with the path $v_0,\dots,v_d$ and attach $q$ additional leaves to $v_1$.

This is the minimum conjecture recorded as Conjecture 1.1 by [Sui and Li](https://doi.org/10.1016/j.dam.2025.08.016) and [Zhang](https://arxiv.org/pdf/2608.06818#page=2). The proof below also covers the previously settled diameters in the statement. Section 5 uses a finite integer calculation.

**Plan.** First prove monotonicity for adding leaves along a path. A threshold strictly above the broom mean will let us discard all but one, two or occasionally three added leaves. For the remaining comparisons, a common polynomial recurrence reduces *unbounded* lengths to a finite test. Finally, condition on matching edges away from a longest path to handle arbitrary trees.

## 2. A monotonicity lemma for decorated paths

A decorated path consists of a spine with any number of additional leaves at each vertex, including its ends. The empty spine is allowed. Write $N(X)=M_X(1)$.

### 2.1. Looking in from one end

Let $X$ have first spine vertex $x$, and let $Y$ be what remains upon removing $x$ and its attached leaves. Set $C(X)$ equal to the number of maximal matchings covering $x$. If $C(X)>0$, let $c(X)$ be their mean size. We claim

$$
N(Y)\le N(X),\qquad m(Y)\le m(X)\le m(Y)+1,
$$

and, whenever defined,

$$
m(X)\le c(X)\le m(Y)+1,\qquad c(X)-m(X)\le \tfrac12. \tag{1}
$$

For the count, extend a matching of $Y$ using a fixed leaf of $x$ if available. Otherwise, match $x$ to the first vertex of $Y$ if that vertex exists and is uncovered, leaving $x$ free in all other cases. This is injective.

For the means use induction on spine length. A single spine vertex is either isolated or the center of a star, which gives the claims. Suppose $Y$ starts at $y$, with remaining tail $Z$. Two choices cover $x$.

* Matching $x$ to one of its leaves gives mean $1+m(Y)$.
* Matching $x$ to $y$ gives mean $1+m(Z)$, since the leaves of $y$ become isolated.

The latter is the smaller or equal mean, and both are in $[m(Y),1+m(Y)]$ by induction. Leaving $x$ free is possible only when it has no leaves and $y$ is covered. This gives mean $c(Y)$, which lies between $m(Y)$ and $1+m(Z)$. This proves all mean bounds except the last half-unit bound.

For that bound only the case with both free and covered matchings of $x$ matters. Here $x$ has no leaves, so

$$
c(X)-m(X)=
\frac{C(Y)}{N(Z)+C(Y)}\big(1+m(Z)-c(Y)\big).
$$

If $Z$ is empty, the parenthesis vanishes. Otherwise let $U$ be the tail after deleting the first spine vertex of $Z$ and its attached leaves. Among the $C(Y)$ choices, matching $y$ to a leaf has mean $1+m(Z)$, and matching it along the spine has $N(U)$ choices of mean $1+m(U)$. Consequently the right side is

$$
\frac{N(U)(m(Z)-m(U))}{N(Z)+C(Y)}
\le \frac{N(U)}{2N(U)}.
$$

Here $N(Z)\ge N(U)$ by injection and $C(Y)\ge N(U)$ by the spine choice. This proves (1).

### 2.2. Adding a leaf anywhere on the spine

**Lemma.** Adding a leaf to a spine vertex never decreases the mean.

Cut at that vertex $v$, writing $L,R$ for the two sides. A specific leaf edge at $v$ contributes $K=N(L)N(R)$ choices of mean

$$
H=1+m(L)+m(R).
$$

Matching $v$ along the spine has mean at most $H$ in either direction by the tail inequality in §2.1. If $v$ already has leaves, adding another therefore cannot decrease the mean.

For the first leaf, the class leaving $v$ uncovered disappears. When nonempty its count $J$ is at most $K$, since the incident spine neighbors must be covered on their respective sides. Its mean is at most $H$ by adding the two half-unit bounds in (1). An absent side contributes zero to the mean and one to the count.

To see the effect of replacement precisely, let the spine-edge choices have count $D$ and mean $b\le H$. Raising the disappearing class's mean to $H$ can only help, and increasing its weight from $J$ to $K$ can only help again, since $b\le H$. If $D=0$, the conclusion follows directly. This proves the lemma.

## 3. Paths and brooms

Let $P_s$ denote the polynomial of a path on $s$ vertices and $A_s=\mu(P_s)$. By considering the first edge, then the second if the first is absent,

$$
P_0=P_1=1,\quad P_2=z,\qquad P_s=z(P_{s-2}+P_{s-3})\quad(s\ge 3). \tag{2}
$$

By §2.1, $0\le A_s-A_{s-1}\le 1$. For $s\ge4$ both bounds are strict. Indeed $A_3=1$ and $A_4=3/2$. Thereafter the covered-end mean $1+A_{s-2}$ lies strictly between $A_{s-1}$ and $1+A_{s-1}$ by induction. The overall mean is at most that covered-end mean, and the uncovered-end class has mean at least $A_{s-1}$ by (1).

For $d=3$ every tree is a double star with positive leaf counts $x,y$ of fixed sum. Its mean is $2-1/(1+xy)$, uniquely minimized up to reversal by taking one count equal to one. Henceforth $d\ge5$.

Matching $v_1$ to a leaf or to $v_2$ gives

$$
M_{B_{d,q}}=z\big((q+1)P_{d-1}+P_{d-2}\big),
\qquad m(B_{d,q})<L_d:=1+A_{d-1}. \tag{3}
$$

As $q$ tends to infinity the mean tends to $L_d$.

If the extra leaves all lie at $v_1,v_{d-1}$, let $x,y$ count the leaves there **including** $v_0,v_d$. Matching both support vertices gives polynomial

$$
z^2\big(xyP_{d-3}+(x+y)P_{d-4}+P_{d-5}\big).
$$

For fixed $x+y$ the mean increases strictly with $xy$. In fact $A_{d-3}\ge A_{d-4}\ge A_{d-5}$ and $A_{d-3}> A_{d-5}$ by (2) and the strict bounds above. Thus $x=1$ or $y=1$ gives precisely the minimizers within this class.

## 4. A finite test for unbounded lengths

This section gives the reason a short integer calculation suffices. For polynomials with nonnegative coefficients put

$$
W(F,G)=F'(1)G(1)-F(1)G'(1).
$$

For nonzero polynomials this has the sign of $\mu(F)-\mu(G)$.

Suppose two polynomial families $F,G$ depend on several integer lengths. In each coordinate $t$ with other coordinates fixed, suppose both satisfy

$$
X_t=z(X_{t-2}+X_{t-3})\qquad (t\ge10). \tag{4}
$$

Keep coordinates below 7 fixed. For each coordinate at least 7 take the three possible base values $7,8,9$. This defines a block of base tuples. The following test works for any such block.

**Comparison test.** To conclude $W(F,G)\ge0$ everywhere in the block and its extension to arbitrarily large lengths, it suffices to check

1. $W(F_u,G_u)\ge0$ at every base tuple $u$.
2. For every unordered pair of distinct base tuples $u,v$ in the block, check

$$
W(F_u,G_v)+W(F_v,G_u)
\ \ge\ k\, |F_u(1)G_v(1)-F_v(1)G_u(1)|, \tag{5}
$$

where $k$ counts the coordinates in which $u,v$ differ. If all diagonal tests are strict, the conclusion is strict.

**Proof.** Write $D_j$ for the generating polynomial of ordered compositions of $j$ into parts 2 and 3, weighted by $z$ per part. Thus $D_0=1$, $D_1=0$ and $D_j=zP_{j-2}$ for $j\ge2$ by (2). For $r\ge3$, (4) gives

$$
X_{7+r}=zD_{r-3} X_7+D_{r-1} X_8+D_{r-2} X_9. \tag{6}
$$

Check $r=3,4,5$ directly and then use the recurrence in $r$. For $r=0,1,2$ simply select the corresponding base value.

The means of any two nonzero coefficients in (6) differ by at most one. For $r=3,4$ all nonzero coefficients are $z$. For $r\ge5$ their means are

$$
2+A_{r-5},\quad 1+A_{r-3},\quad 1+A_{r-4}.
$$

Apply the bounds on consecutive increments of $A$ in §3.

Expanding one coordinate at a time gives $F=\sum_u p_u F_u$ and $G=\sum_u p_u G_u$ with the **same** products $p_u$ of coefficients. Drop zero products. Then $|\mu(p_u)-\mu(p_v)|\le k$ by additivity. Bilinearity of $W$ gives diagonal contributions $p_u(1)^2 W(F_u,G_u)$. Grouping the two orders of an off-diagonal pair gives $p_u(1)p_v(1)$ times

$$
\begin{aligned}
 &W(F_u,G_v)+W(F_v,G_u)\\
 &\quad +(\mu(p_u)-\mu(p_v))
 \big(F_u(1)G_v(1)-F_v(1)G_u(1)\big).
\end{aligned}
$$

This is nonnegative by (5). At least one product is nonzero, proving also the strict assertion. $\square$

## 5. The leaf comparisons

Write $T_d[i_1,\ldots,i_q]$ for the path $v_0,\dots,v_d$ with one extra leaf at each listed position, repetitions allowed. A position in $2,\ldots,d-2$ will be called interior. Use $F=M_T$ in each row.

| Family | Coordinates | $d$ | $T$ | $G$ |
|---|---|---|---|---|
| I | $a,c\ge2$ | $a+c$ | $T_d[a]$ | $M_{B_{d,1}}$ |
| II | $a,c\ge2$ | $a+c$ | $T_d[a,a]$ | $zP_{d-1}$ |
| III | $a,c\ge1$, $g\ge0$, $\max(a,c)\ge2$ | $a+c+g+1$ | $T_d[a,a+g+1]$ | $zP_{d-1}$ |

In III, $g$ counts unmarked vertices strictly between the two positions. These families include some harmless cases at $d=4$.

**Why (4) applies.** Each marked vertex must be matched, since it has a leaf. Fix all matching edges incident to marked vertices, counting a shared edge once. Keep only compatible choices. After removing the covered vertices, all unused added leaves are isolated. Each run of unmarked spine vertices becomes a path on $t-b$ vertices, where $t$ is its length before removal and $0\le b\le2$ counts ends used by the fixed edges. Its matching polynomial is $P_{t-b}$, since edges to deleted vertices are already blocked. For $t\ge7$ the available boundary choices are independent of $t$, and each summand is a fixed factor times $P_{t-b}$. Thus the three lengths $t,t-2,t-3$ for $t\ge10$ obey (4). The comparison polynomials $G$ obey it by (2) and (3).

**Finite calculation.** The script [verify.mjs](verify.mjs) uses pairs $(F(1),F'(1))$ of arbitrary-precision integers. Here is a replication procedure.

1. Enumerate the tuples in the table through 9 inclusive in each coordinate. Group them by replacing every coordinate $\ge7$ with 7 in the group key.
2. Compute the pairs by scanning the spine. At the next vertex one may leave it uncovered only if it has no leaves and the preceding vertex is covered or absent. One may instead select one out of its $\ell$ leaf edges or take the edge to the next vertex if present. A selected edge sends a suffix pair $(m,s)$ to $(m,s+m)$, multiplied by $\ell$ for the leaf choice. Advance one vertex for a leaf, two for a spine edge. The empty suffix contributes $(1,0)$. Sum the allowed pairs.
3. Compute the diagonal signs and the left side minus the right side of (5) for every unordered pair within each group.

| Family | Diagonal tests | Mixed tests | Smallest mixed difference |
|---|---:|---:|---:|
| I | 64 | 66 | 163 |
| II | 64 | 66 | 62 |
| III | 800 | 1392 | 44 |

All diagonal tests are positive except for these lists of **leaf positions**.

* At $d=6$, the lists $[3,3]$, $[1,3]$, $[3,5]$ give equality with $L_6$.
* At $d=8$, the lists $[4,4]$, $[1,4]$, $[4,7]$ give means $15/4$, $34/9$, $34/9$, respectively. These fall below $L_8=19/5$ but exceed $m(B_{8,2})=70/19$.

Every exceptional tuple has all coordinates below 7 and so forms a singleton block. By §4 the remaining comparisons hold strictly for **all** lengths. One last direct check at $d=8$ gives $m(T)\ge19/5$ for all 80 nondecreasing triples from $1,\dots,7$ containing an interior position. The script checks this too.

**Consequence.** For a decorated diametral path with an interior attachment, a single extra leaf gives strict inequality against the broom by I. With at least two extra leaves retain two including an interior one. By II and III their mean is at least $L_d$, except for the three lists at $d=8$. In these exceptions, compare directly if there are exactly two extra leaves and retain three including an interior one otherwise. Restoring any omitted leaves cannot decrease the mean by §2.2. Equation (3) proves strict inequality in every case. Section 3 handles all other decorations, including the bare path.

## 6. Passing to arbitrary trees

Fix a diametral path $P$ in $T$, and suppose some vertex lies at distance at least two from $P$. Partition the maximal matchings by their **exact** set $J$ of edges with both endpoints outside $P$. Take any nonempty class.

Delete all endpoints of $J$, recording their $|J|$ edges. In the remaining graph no further edge off the path with both endpoints outside $P$ may be selected. To block each such edge, one endpoint must be matched to the path. At most one endpoint can be adjacent to $P$, since $T$ is a tree. Thus each such edge forces a specific edge to $P$. An impossible or conflicting demand would make the class empty.

Erase those unselectable off-path edges and discard isolated vertices away from $P$. This leaves a decorated path $H$ with a set of forced leaf edges. The class corresponds bijectively to maximal matchings of $H$ containing these edges, with $J$ restored. Indeed, the erased edges are blocked by the forced edges, and edges at deleted endpoints are blocked by $J$.

To compute the conditional mean, replace the leaf of each distinct forced edge by $t$ copies with the same parent. A maximal matching of $H$ using $j$ forced edges gives exactly $t^j$ matchings of the same size, and collapsing the copies recovers it. The largest possible $j$ equals the number of forced edges because the class is nonempty. As $t\to\infty$ the mean on the enlarged path therefore tends to the required conditional mean on $H$.

* If $J$ is nonempty, every enlarged path has mean at least $A_{d+1}$ by §2.2. Restoring $J$ gives at least $1+A_{d+1}\ge L_d$.
* If $J$ is empty, some edge off $P$ forces a leaf edge, by the distance assumption. Hence the number $q_t$ of leaves outside $P$ tends to infinity. None is at an endpoint of $P$ by maximality of its length. The decorated-path result gives a lower bound $m(B_{d,q_t})$, which tends to $L_d$ by (3).

Thus each class has mean at least $L_d$, strictly above the broom at the original order. Averaging over the classes finishes the theorem. $\square$

---

The proof depends on the finite comparisons in §5. [crosscheck.mjs](crosscheck.mjs) independently computes the required graph counts by enumerating edge subsets and also tests small trees. The small-tree experiment is separate from the proof.
