# Decomposing graphs under degree constraints

Which minimum degree forces a graph to split into two parts that both keep a
prescribed minimum degree? Thomassen conjectured in 1983 that $s+t+1$ is enough
for parts of minimum degree at least $s$ and at least $t$. Stiebitz proved it
[in 1996](https://doi.org/10.1002/%28SICI%291097-0118%28199611%2923:3%3C321::AID-JGT12%3E3.0.CO;2-H),
in a form where the two constants become functions on the vertices.

[The statement](Challenge.lean) contains four theorems about finite simple
graphs. [The proof](Solution.lean) covers all of them.

| Theorem | Content |
|---|---|
| `stiebitz` | If $d(v)\ge a(v)+b(v)+1$ for every vertex $v$, the vertices split into two nonempty parts $A$ and $B$ with $d_A(v)\ge a(v)$ on $A$ and $d_B(v)\ge b(v)$ on $B$. |
| `stiebitz_minDegree` | Minimum degree at least $s+t+1$ gives two induced subgraphs of minimum degree at least $s$ and at least $t$. |
| `stiebitz_sharp` | The complete graph on $s+t+1$ vertices has degree $s+t$ and no such partition, for all $s$ and $t$. |
| `stiebitz_parts` | If $d(v)\ge f_1(v)+\dots+f_k(v)+k-1$ for every $v$, with $k\ge 1$, the vertices split into $k$ nonempty parts with inner degree at least $f_i(v)$ in part $i$. |

## Place in the literature

The theorem belongs to structural graph theory, where vertex partitions under
degree constraints are an active topic. It has been extended repeatedly.
Kaneko (1998) showed that $s+t$ is enough for triangle-free graphs and
$s,t\ge 1$, and Diwan (2000) that $s+t-1$ is enough for girth at least five and
$s,t\ge 2$. Bazgan,
Tuza and Vanderpooten (2007) gave
[polynomial-time algorithms](https://doi.org/10.1016/j.dam.2006.10.005) that find
the partitions. Ban (2017) treated
[weighted graphs](https://arxiv.org/abs/1702.00205), and Schweser and Stiebitz
[multigraphs](https://arxiv.org/abs/1703.08502). Later extensions include
[Zeng and Zu](https://arxiv.org/abs/2009.02175), who call the theorem a
"celebrated result", and [Wei, Liu, Wu and
Stanić](https://arxiv.org/abs/2509.23078) in 2025.

## Sources

Of the 1996 paper we read only the abstract, which states the case of constants.
The version with functions follows Schweser and Stiebitz, and the version for
$k$ parts follows Corollary 11 of Bazgan, Tuza and Vanderpooten. Both attribute
the result to the 1996 paper. We cite Thomassen, Kaneko and Diwan through later
papers. The mathematics is known, and the contribution here is the
formalization. The [metadata](formalization.yaml) records what was read, the
scope and the checks.

## Proof outline

The proof for two parts follows Ban, who based his on Stiebitz's. A set $X$ is
*$f$-good* if $d_X\ge f$ on $X$, and *$f$-degenerate* if every nonempty
$H\subseteq X$ has a vertex with $d_H\le f$.

1. A disjoint pair of nonempty sets, one $a$-good and one $b$-good, extends to a
   partition of the same kind. Take the first set as large as possible.
2. Suppose no partition has an $a$-degenerate and a $b$-degenerate part. A
   smallest nonempty $a$-good set $A$ is proper and $a$-degenerate, so its
   complement contains a nonempty $b$-good set.
3. Otherwise take such a partition that maximizes
   $e(A)+e(B)+\sum_A b+\sum_B a$. If $A$ had no nonempty $a$-good subset, some
   vertex could move from $B$ to $A$ and increase this sum. The same holds for
   $B$, so step 1 applies.

These steps are in [Basic](StiebitzPartition/Basic.lean).
[MinDegree](StiebitzPartition/MinDegree.lean) has the constant case and the
sharpness, and [Parts](StiebitzPartition/Parts.lean) the induction on $k$.

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux,
run the following commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholders in `Challenge.lean` mark the statements to compare.
The solution uses only `propext`, `Classical.choice` and `Quot.sound`.
The [repository license](../LICENSE) is Apache-2.0.
The project is AI-assisted, as recorded in the metadata.
