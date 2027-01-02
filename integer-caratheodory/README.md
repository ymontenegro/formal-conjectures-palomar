# Integer Carathéodory bounds and clique covers of perfect graphs

W. Cook, J. Fonlupt and A. Schrijver proved two bounds on how many different objects a solution
needs in [*An Integer Analogue of Carathéodory’s Theorem*](https://ir.cwi.nl/pub/10058/10058D.pdf), Journal of Combinatorial Theory,
Series B 40 (1986), 63–70. [Challenge.lean](Challenge.lean) states both results for comparison.
The solution imports the original statements in [Statement.lean](Statement.lean) and
[GraphChallenge.lean](GraphChallenge.lean).

## Theorem 1. Lattice points in a cone

Every lattice point of a pointed rational cone of dimension $n≥1$ is a nonnegative integer
combination of at most **$2n−1$ members** of a given Hilbert basis.
[CFS.solved](Solution.lean) checks `cook_fonlupt_schrijver` against `TheoremOne`.

A finite family of integer vectors generates the real cone. Its real rank equals the dimension
of the cone. Pointedness means the cone meets its negative only at the origin. The Hilbert basis
condition requires a natural combination for every lattice point of the cone. The family may
contain zero vectors, repetitions and redundant generators, as on pp. 63–64. Support counts
indices with positive coefficient, regardless of multiplicity. Dimension zero is excluded since
$2n−1$ would be negative. [Examples](Examples.lean) checks the trivial cone, the ray generated
by 0 and 1, the origin and a point of multiplicity ten.

### Proof

[BasicOptimum](BasicOptimum.lean) fixes the coefficients of zero generators at zero. Otherwise
their sum could grow without bound. On a dependent support choose a nonzero relation $d$ with
$\sum d_i≤0$. Some $d_i$ is positive, since pointedness rules out a nonzero nonnegative relation
on nonzero generators. Subtract $td$ from the coefficient vector $y$, with
$t=\min_{d_i>0} y_i/d_i$. This preserves the point, keeps the sum from decreasing and reduces
support. Every independent support admits at most one representation. Finitely many such supports
therefore give a maximum sum attained on at most $n$ indices.

[Rounding](Rounding.lean) follows [p. 65](https://ir.cwi.nl/pub/10058/10058D.pdf#page=3). Write $f_i=⌊y_i⌋$ and represent
the integer residual $w-\sum_i f_i a_i$ by natural coefficients $z$ using the Hilbert basis,
discarding zero generators. Optimality gives $\sum z_i≤\sum(y_i-f_i)<n$, also for empty support
because $n>0$. Adding $z$ to $f$ uses at most $n+(n-1)$ indices.

For $n≥2$, [András Sebő, Theorem 2.1](https://www.math.uwaterloo.ca/~bico/bellairs/seboipco.pdf#page=8) gives $2n−2$ under the minimal basis
convention of pp. 432–433 (IPCO 1990, pp. 438–439). See the [remark on p. 69](https://ir.cwi.nl/pub/10058/10058D.pdf#page=7)
and [Iskander Aliev, Martin Henk, Mark Hogan, Stefan Kuhlmann and Timm Oertel](https://arxiv.org/pdf/2211.03150v2#page=2),
*New Bounds for the Integer Carathéodory Rank*, equation (3) and reference 26, for the distinction
from asymptotic rank. The Lean proof covers the 1986 bound.

## Theorem 4. Weighted clique covers

For any natural vertex weights on a perfect graph with $n$ vertices, a minimum-cost cover exists
with **at most $n$ distinct cliques**. [CFS.Graph.solved_four](CliqueBound.lean) checks
`cook_fonlupt_schrijver_four` against `TheoremFour`.

A cover assigns a natural multiplicity to every vertex subset. Each used subset is a clique.
Each vertex $v$ appears at least $w(v)$ times. Cost counts all copies. Support counts the subsets
used. [GraphExamples](GraphExamples.lean) checks the empty graph and one vertex of weight ten.
Decidable equality on vertices can be chosen classically.

As on [p. 67](https://ir.cwi.nl/pub/10058/10058D.pdf#page=5), every induced subgraph must admit a clique cover and an
independent set of equal size. This unweighted condition characterizes perfection by weak duality
and finite attainment. Cook, Fonlupt and Schrijver credit [L. Lovász (1972)](https://doi.org/10.1016/0012-365X(72)90006-4) with weighted
duality. Their proof uses the rank of active rows of a linear program.

### Proof

Induct on the sum of weights. We prove both the support bound and equality of the minimum cost
with the maximum independent-set weight $k$. For $k=0$ take the empty cover.

1. [WeightedCover](WeightedCover.lean) proves weak duality by double counting. At equality,
   every used clique meets every maximum-weight independent set exactly once. For binary weights
   apply perfection on the support. Otherwise lower one weight $w(v)≥2$ by one and take a clique
   $Q$ of the inductive optimum containing $v$. Every old optimum avoiding $v$ is still optimal
   after this decrease, so $Q$ meets all old optima.
2. [Residual](Residual.lean) takes the best weight $b<k$ disjoint from $Q$. Subtract $k-b$ on
   $Q$, truncating at zero. The new maximum is $b$. For an independent set meeting $Q$ at $x$,
   either the full amount was subtracted or deleting $x$ gives the bound. All old optima remain
   optimal and a new one misses $Q$.
3. [CliqueBound](CliqueBound.lean) uses the subspace of real vectors with equal sums over all
   optimal independent sets. Its dimension drops because the indicator of $Q$ separates the old
   optima from the new one. Adding $k-b$ copies of $Q$ to the residual cover costs $k$ in total
   and adds at most one distinct clique. The initial dimension is at most $n$.

The result is existential and gives no running-time bound.

## Lean sources and related work

The only direct dependency is [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE),
by the Mathlib community. [Clique.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Clique.lean) by Yaël Dillies and Bhavik Mehta provides
`SimpleGraph.IsClique` and `SimpleGraph.IsIndepSet`. The following projects were consulted
for comparison. We did not copy or import their code.

- [The Formal Papers Authors](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/CITATION.cff#L2-L8), [Apache 2.0](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/LICENSE).
  [GraverBasis](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Optimization/IntegerProgramming/GraverBasis.lean#L734-L743) bounds conformal decompositions of nonzero integer kernel
  vectors by the real kernel dimension. Theorem 1 treats arbitrary Hilbert bases of pointed cones.
- Formal Papers [2023](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/LICENSE) and [2024](https://github.com/google-deepmind/formal-papers-2024/blob/fa87d36320a2618e0579d4e98164f5dd451ec118/LICENSE), both Apache 2.0.
  [IntegerBounds](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2311.06582/Papers/arxiv_2311_06582/IntegerBounds.lean#L92-L103) for [Rodrigo Raya](https://arxiv.org/abs/2311.06582) and
  [Caratheodory](https://github.com/google-deepmind/formal-papers-2024/blob/fa87d36320a2618e0579d4e98164f5dd451ec118/arxiv/2409.03681/Papers/arxiv_2409_03681/Caratheodory.lean#L23-L31) for [Lars Rohwedder and Karol Węgrzycki](https://arxiv.org/abs/2409.03681)
  include Eisenbrand–Shmonin bounds depending on coefficient size.
- [Formal Papers 2022](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/LICENSE), Apache 2.0.
  [PerfectGraphGame](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2209.04903/Papers/arxiv_2209_04903/PerfectGraphGame.lean#L234-L248) proves weighted duality by replication, producing
  nonempty cliques and an independent set of matching weight. The [module](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2209.04903/Papers/arxiv_2209_04903/PerfectGraphGame.lean#L3-L11)
  credits [Vijay V. Vazirani](https://arxiv.org/abs/2209.04903v2), CC BY 4.0.
- [The Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/blob/0cd6d2dfa0234c34a906974f211ac745f8479110/TauCeti/Combinatorics/SimpleGraph/Perfect/CliqueBlowup.lean#L1-L5), [Apache 2.0](https://github.com/TauCetiProject/TauCeti/blob/0cd6d2dfa0234c34a906974f211ac745f8479110/LICENSE).
  [CliqueBlowup](https://github.com/TauCetiProject/TauCeti/blob/0cd6d2dfa0234c34a906974f211ac745f8479110/TauCeti/Combinatorics/SimpleGraph/Perfect/CliqueBlowup.lean#L32-L47) constructs an exact weighted cover by independent sets via
  replication. On the [complement](https://github.com/TauCetiProject/TauCeti/blob/0cd6d2dfa0234c34a906974f211ac745f8479110/TauCeti/Combinatorics/SimpleGraph/Perfect/Complement.lean#L159-L169) this yields an optimal clique cover.
  These duality results control the cost. Theorem 4 also bounds the number of distinct cliques.
- ATLAS, copyright Meta Platforms, Inc. and affiliates.
  [PerfectGraphStableSetPolytope](https://github.com/facebookresearch/atlas-lean/blob/97ec02d03393309886ba140f7e76d8f2a7438b6f/library/MathlibExt/Combinatorics/SimpleGraph/PerfectGraphStableSetPolytope.lean#L71-L85) uses replication in `mem_stab_of_nat_weights`.
  [LovaszThetaWeighted](https://github.com/facebookresearch/atlas-lean/blob/97ec02d03393309886ba140f7e76d8f2a7438b6f/library/MathlibExt/Combinatorics/SimpleGraph/LovaszThetaWeighted.lean#L129-L139) defines minimum weighted clique cover cost.
  Its [license](https://github.com/facebookresearch/atlas-lean/blob/97ec02d03393309886ba140f7e76d8f2a7438b6f/LICENSE) prefixes the Apache 2.0 text with a notice about developing
  or evaluating machine learning models.

On 31 December 2026 we searched GitHub code, Palomar, the web and local
copies of Mathlib, Tau Ceti, Formal Conjectures and Left to Solve by
authors and terms including Fonlupt, integer Carathéodory, Hilbert basis,
weighted clique cover, w-covering and distinct cliques. GitHub's CLI and
API returned different counts for quoted terms, so the search included
both. We found no other Lean proof of either full statement in these
sources. The indexes are incomplete and we claim no priority.

## Local checks

Run these commands from this directory. The last command uses Bubblewrap on Linux.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

Both placeholders in [Challenge.lean](Challenge.lean) mark the statements that Comparator checks
against [Solution.lean](Solution.lean). The proofs use only `propext`, `Classical.choice` and
`Quot.sound`. See the [Apache 2.0 license](../LICENSE). This project is AI-assisted, as recorded
in [formalization.yaml](formalization.yaml).
