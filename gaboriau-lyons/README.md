# The Gaboriau–Lyons theorem

This project is a Lean proof of a theorem of Damien Gaboriau and Russell Lyons, *A measurable-group-theoretic
solution to von Neumann's problem*
([Inventiones Mathematicae 177 (2009), 533–540](https://doi.org/10.1007/s00222-009-0187-5);
[arXiv:0711.1643](https://arxiv.org/abs/0711.1643)). It is Theorem 1 there:

> For every countable discrete nonamenable group $\Gamma$ there is a measurable, essentially free and ergodic
> action of the free group $F_2$ on $([0,1]^\Gamma,\mathrm{Leb}^\Gamma)$ such that almost every orbit of the
> Bernoulli action of $\Gamma$ decomposes into orbits of $F_2$.

(This is our paraphrase.) Von Neumann's problem asks whether a nonamenable group must contain a free group on two
generators. The answer is negative for subgroups, by Ol'shanskii. The theorem gives a positive answer when
subgroups are replaced by orbits of actions.

The theorem is due to Gaboriau and Lyons. The proof formalized here follows a different route, described below.

## Statements

[The statements](Challenge.lean) use only Mathlib. Two forms of the theorem are compared:

- `exists_free_ergodic_action`: there is a measure-preserving, essentially free and ergodic action of $F_2$ such
  that, for almost every $x$, the $F_2$-orbit of $x$ is contained in its $\Gamma$-orbit.
- `exists_orbit_decomposition`: the same conclusion written out in terms of orbits. For almost every $x$, the
  $\Gamma$-orbit of $x$ contains the $F_2$-orbit of each of its points, so it is a union of $F_2$-orbits. Here
  ergodicity is stated for the sets that are invariant up to null sets.

## The proof

Write $X=[0,1]^\Gamma$, $\mu=\mathrm{Leb}^\Gamma$ and $(g\cdot x)(k)=x(g^{-1}k)$. The group $\Gamma$ is infinite,
because it is not amenable. The Bernoulli action is then essentially free and mixing:
$\mu(S\cap g^{-1}T)\to\mu(S)\mu(T)$ as $g\to\infty$.

The plan is to put random edges on the orbits of $\Gamma$, in infinitely many independent levels. The edges of
the levels $1,2,\dots$ produce an ergodic transformation $T$ of $X$. The edges of level $0$ that are bridges of
the whole graph produce a second transformation $U$, and $T,U$ generate a free action.

### 1. A kernel and a weight, from nonamenability

*There are a symmetric function $G\ge 0$ on $\Gamma$, finite at every point, a function $w$ with $0<w<\infty$ and
a constant $C$ such that*
$$\sum_s G(s)=\infty\qquad\text{and}\qquad \sum_s G(s)\,w(su)\le C\,w(u)\quad\text{for every }u\in\Gamma.$$

Take a symmetric probability $\nu$ on $\Gamma$ with full support. By Kesten's criterion, convolution by $\nu$ has
norm at most some $r<1$ on $\ell^2(\Gamma)$, so $\nu^{*n}(u)\le r^n$. Choose $1<R<1/r$ and let
$$G=\sum_{n\ge0}\nu^{*n},\qquad w=\sum_{n\ge0}R^n\nu^{*n}.$$
Both are finite, $w>0$, and $\sum_sG(s)=\sum_n1=\infty$. Since $\nu$ is symmetric, $\sum_s\nu(s)w(su)=(\nu*w)(u)\le
w(u)/R$. Iterating and adding over $n$ gives the inequality with $C=1/(1-1/R)$.

This is the only step that uses nonamenability. We prove the direction of Kesten's criterion that it needs. If
the norm were not less than $1$, uniform convexity would give almost invariant unit vectors in $\ell^2(\Gamma)$,
their squares would be almost invariant densities in $\ell^1(\Gamma)$, and a limit of these would be an invariant
mean.

### 2. Long-range percolation

Up to null sets, the uniform variable at each vertex encodes countably many independent uniform labels, which
generate the same σ-algebra. We index them by pairs $c=(l,j)$, where $l\ge0$ is the level and
$j$ runs through an enumeration $\gamma_0,\gamma_1,\dots$ of $\Gamma\setminus\{1\}$. The edge $(c,x)$ joins $x$ to
$\gamma_jx$. It is open if the label $c$ of $x$, read at the coordinate $1$, is at most
$$p_{l,j}=\min(\delta\,2^{-l}G(\gamma_j),\,1).$$
Every level has infinite mass, $\sum_jp_{l,j}=\infty$. If $\delta$ is small, step 1 and the symmetry of $G$ give
$\kappa<1$ with
$$\sum_{l,j}p_{l,j}\bigl(w(\gamma_ju)+w(\gamma_j^{-1}u)\bigr)\le\kappa\,w(u)\quad\text{for every }u.$$

At a point $x$ with trivial stabilizer, the orbit is a copy of $\Gamma$. The labels of different vertices are
independent, so different edges of this copy are open independently.

### 3. Almost all open edges are bridges

*The open edges that are not bridges have finite total measure:*
$\sum_c\mu\{x:(c,x)\text{ is open and is not a bridge}\}\le\sum_{k\ge2}\kappa^k$.

If an open edge is not a bridge, its ends are joined by a simple path of open edges that avoids it. Together they
form a closed path that begins with the edge, has length $k\ge2$ and does not repeat edges. The probability that
a given closed path with distinct edges is open is the product of the probabilities of its edges. To add over all
closed words of length $k$, weigh each word by $w$ at its final vertex. The inequality of step 2, applied $k$ times
from the vertex $1$, bounds the sum over all words by $\kappa^kw(1)$. A closed word ends at $1$, so the factor
$w(1)$ cancels.

Level $0$ has infinite mass, so its bridges have infinite total measure. For
each $j$, remove from the set of points $x$ whose edge $((0,j),x)$ is open a measurable set that contains the
non-bridges and has the same outer measure as them. The result is a measurable set $E_j$ of points whose edge is an
open bridge, and $\sum_j\mu(E_j)=\infty$. Step 6 only needs $\sum_j\mu(E_j)\ge1$.

### 4. Matching two sets along open edges, from mixing

*Let $A,B\subseteq X$ have the same measure and depend only on the labels of the levels up to $n$. Then the open
edges of level $n+1$ match almost all of $A$ with almost all of $B$.*

Go through $\gamma_0,\gamma_1,\dots$ in order. At step $j$, match $x$ with $\gamma_jx$ whenever $x$ is still free in
$A$, $\gamma_jx$ is still free in $B$, and the edge is open. The free sets $A_j,B_j$ depend only on earlier labels,
so the measure matched at step $j$ is $p_{n+1,j}\,\mu(A_j\cap\gamma_j^{-1}B_j)$, and the sum of these numbers is at
most $1$. Suppose that the sets $A_\infty,B_\infty$ that are never matched had positive measure. By mixing,
$\mu(A_\infty\cap\gamma_j^{-1}B_\infty)$ is at least a constant $c>0$ for all but finitely many $j$. The sum would
then be infinite, because $\sum_jp_{n+1,j}=\infty$.

### 5. An ergodic transformation along the open edges

*There is an ergodic transformation $T$ of $(X,\mu)$ such that $x$ and $Tx$ are joined by open edges of the levels
$1,2,\dots$*

We build finite partial classes in stages. After $n$ stages there is a base $Y_n$ of measure $2^{-n}$, and almost
every point lies in a class of $2^n$ points with exactly one in $Y_n$. Fix a countable family of sets that is dense
in the measurable sets of $X$, each one depending on the labels of finitely many levels, and a schedule that
attends to each set infinitely often, at stages $n$ for which the set depends only on the levels up to $n$. If $D$
is the set attended to at stage $n$, let $f(y)$ be the proportion of $D$ in the class of $y\in Y_n$. Divide $Y_n$
into two halves at a median of $f$. Step 4 matches the halves along open edges of level $n+1$, and one of them is the
new base $Y_{n+1}$. The labels of level $0$ provide a σ-algebra without atoms, so that the halves exist from the
first stage.

Each new proportion is the average of a value above the median and one below it. The oscillation of $f$ is
therefore at least halved when $D$ is attended to, and it does not increase at the other stages. In the limit,
the proportion of $D$ in the classes tends to $\mu(D)$. By density, every measurable set that is invariant under all
the matchings is null or conull. The odometer of the tower is a transformation $T$ with the same orbits as the
matchings, so it is ergodic.

### 6. From bridges to a free action

*Let $T$ be ergodic with $Tx\in\Gamma x$, and let $E_j\subseteq X$ satisfy $\sum_j\mu(E_j)\ge1$. Suppose that every edge from
$x\in E_j$ to $\gamma_jx$ is a bridge of the graph formed by the orbits of $T$ and all these edges. Then there is a
transformation $U$ inside the orbits of $\Gamma$ such that $T$ and $U$ generate an essentially free action of
$F_2$.* The action is ergodic because $T$ is.

By ergodicity, any two sets of positive measure are joined by a power of $T$ on a set of positive measure. A greedy
matching over all pairs of powers therefore gives almost every $y\in X$ an edge $a(y)=(j,x)$ of its own, with $x\in E_j$
in the $T$-orbit of $y$, and a target $U(y)$ of its own in the $T$-orbit of $\gamma_jx$. Indeed, suppose that a set of
positive measure of points $y$ remained without an edge. The edges and the targets already used would have total
measure less than $1$. Since $\sum_j\mu(E_j)\ge1$, edges of positive total measure and a set of targets of positive
measure would also remain unused, and some pair of powers of $T$ would match more points. The map $U$ is injective and
preserves the measure, so it is invertible up to null sets.

Suppose that a nontrivial reduced word in $T$ and $U$ fixes a point. It describes a closed walk that moves along
$T$-orbits and crosses the edge $a(y)$ each time that $U^{\pm1}$ is applied. If it crosses no edge, a nonzero power
of $T$ fixes the point, which is excluded because $T$ is aperiodic almost everywhere. Otherwise, some edge is crossed
at least twice, because an edge crossed exactly once by a closed walk is not a bridge. Take two crossings of the same
edge that are as close as possible in the word.

- If they go in the same direction, the walk between them joins the ends of the edge without using it, and the edge is
  not a bridge.
- If they go in opposite directions, the walk between them is closed. If it crosses an edge, it crosses it only once,
  by the choice of the pair, and that edge is not a bridge. If it crosses none, the word contains
  $U^{\mp1}T^nU^{\pm1}$. The edge determines $y$, so $T^n$ fixes a point, $n=0$, and the word is not reduced.

The Lean proof organizes this as an induction on the word: the last edge crossed separates the starting point from
the current one.

### 7. Conclusion

Apply step 6 to the transformation of step 5 and the bridges of step 3. The $T$-orbits are joined by open edges of
the levels $1,2,\dots$, so a bridge of the open graph is also a bridge of the graph of step 6. This gives the
theorem.

## How this route differs from the article

The article gives two proofs. Both first obtain an ergodic subrelation of cost in $(1,\infty)$ from percolation or
from spanning forests on a Cayley graph. One combines a wired uniform spanning forest with a
free minimal spanning forest. The other uses the interval $p_c<p_u$ given by Pak and Smirnova-Nagnibeda for a
suitable Cayley graph, and results of Kechris and Miller and of Pichot to pass to a treeable subrelation. In both,
ergodicity comes from the indistinguishability of infinite clusters, of Lyons and Schramm, and the theory of cost
and a lemma of Hjorth lead to a free action of $F_2$.

| In the article | Here |
|---|---|
| Indistinguishability of infinite clusters gives ergodicity | Step 5 builds an ergodic transformation, from mixing and medians |
| Ends of clusters and cost give a subrelation of cost larger than $1$ | Step 3 bounds the closed paths with the weight $w$ and counts bridges |
| A lemma of Hjorth turns cost into a free action of $F_2$ | Step 6, where one generator is given in advance |
| Reduction to a finitely generated subgroup | Not needed: the percolation uses all elements of $\Gamma$ |

We did not find this combination of arguments in the literature that we consulted. Its ingredients have antecedents:
counting cycles with the spectral radius (Kun, Thom), ergodic hyperfinite subgraphs (Tucker-Drob, Tserunyan), and sliding
edges along an ergodic base (Hjorth, Kechris and Miller, Miller and Tserunyan). We make no claim of novelty or priority.
The search was limited. In particular, we did not consult the article of Hjorth or the book of Kechris and Miller.

## Credits

- **Gaboriau and Lyons** for the theorem ([Invent. Math. 177 (2009)](https://doi.org/10.1007/s00222-009-0187-5),
  [arXiv:0711.1643](https://arxiv.org/abs/0711.1643)).
- **Kesten** for the criterion of step 1: *Symmetric random walks on groups*
  ([Trans. Amer. Math. Soc. 92 (1959), 336–354](https://doi.org/10.1090/S0002-9947-1959-0109367-6)) and *Full Banach
  mean values on countable groups* ([Math. Scand. 7 (1959), 146–156](https://doi.org/10.7146/math.scand.a-10568)).
- **Kun** and **Thom** for the closest antecedents that we found of steps 1 to 3.

  Kun, *Expanders have a spanning Lipschitz subgraph with large girth*, versions
  [1](https://arxiv.org/abs/1303.4982v1) and [2](https://arxiv.org/abs/1303.4982v2) of arXiv:1303.4982 (2013), gives
  other proofs of theorems of this kind for finitely generated groups, with generators that move points a bounded
  distance. Both versions bound the number of cycles with the spectral radius and obtain a forest of large degree from
  the Lovász local lemma. Version 1 deduces the theorem of Gaboriau and Lyons from this forest and the lemma of Hjorth.
  Version 2 builds the action without that lemma and does not state that it is ergodic. Version 3 of the same entry is a
  different article, by Benjamini, Frączyk and Kun, without these proofs.

  Thom, *The expected degree of minimal spanning forests*
  ([Combinatorica 36 (2016), 591–600](https://doi.org/10.1007/s00493-014-3160-x),
  [arXiv:1306.0303v1](https://arxiv.org/abs/1306.0303v1)), counts cycles with the spectral radius to bound the degree of
  the free minimal spanning forest from below, enlarges the generating multiset to make that degree large, and in this
  way simplifies a part of the proof of Gaboriau and Lyons. For ergodicity it refers to Chifan and Ioana.
- **Tucker-Drob** and **Tserunyan** for the general result behind step 5: an ergodic measure-preserving graph with
  countable degrees contains an ergodic hyperfinite subgraph. The proof of Tucker-Drob is unpublished, and we know it
  through the next two articles. Tserunyan, *Pointwise ergodic theorem for locally countable quasi-pmp graphs*
  ([J. Mod. Dyn. 18 (2022), 609–655](https://doi.org/10.3934/jmd.2022019),
  [arXiv:1805.02607v9](https://arxiv.org/abs/1805.02607v9), Theorem 1.3), proves it by other means and without assuming
  that the measure is preserved. Step 5 is a direct construction for the graphs used here.
- **Miller and Tserunyan**, *Edge sliding and ergodic hyperfinite decomposition*
  ([arXiv:1704.06019v2](https://arxiv.org/abs/1704.06019v2)), for the closest antecedent that we found of step 6. They
  prove the theorem of Hjorth by sliding edges (Corollary 6.11), with a version over a given ergodic base (Theorems 1.5
  and 6.13) and another in which every generator is ergodic (Corollary 6.15). They also obtain ergodicity by reducing the
  oscillation of averages by a fixed proportion, as step 5 does with medians. We read parts of this article before we
  chose the route formalized here.
- **Hjorth** for the lemma that step 6 replaces: *A lemma for cost attained*
  ([Ann. Pure Appl. Logic 143 (2006), 87–102](https://doi.org/10.1016/j.apal.2005.05.034)). We know it through the
  articles of Gaboriau and Lyons and of Miller and Tserunyan.
- **Kechris and Miller**, *Topics in Orbit Equivalence*
  ([Lecture Notes in Mathematics 1852, 2004](https://doi.org/10.1007/b99421)), Lemmas 28.11 and 28.12, and **Pichot**, in
  his thesis (ENS Lyon, 2005), Corollary 40, for treeable subrelations that keep an ergodic transformation. We cite both
  through Gaboriau and Lyons.
- **Lyons and Schramm**, *Indistinguishability of percolation clusters*
  ([Ann. Probab. 27 (1999), 1809–1836](https://doi.org/10.1214/aop/1022677549)), for the theorem that the article uses and
  this route avoids.

We did not read the articles of Kesten, Hjorth, and Lyons and Schramm, the book of Kechris and Miller, or the thesis of
Pichot. We cite them through the other sources.

Later work related to the theorem:

- Bowen, *Finitary random interlacements and the Gaboriau–Lyons problem*
  ([arXiv:1707.09573](https://arxiv.org/abs/1707.09573)), extends it to every nontrivial base space.
- Bowen, Hoff and Ioana, *von Neumann's problem and extensions of non-amenable equivalence relations*
  ([arXiv:1509.01723](https://arxiv.org/abs/1509.01723)), extend it to Bernoulli extensions of nonamenable equivalence
  relations.
- Chen, Terlov and Tserunyan, *Nonamenable subforests of multi-ended quasi-pmp graphs*
  ([arXiv:2211.07908](https://arxiv.org/abs/2211.07908)), generalize a result on subforests that one of the proofs of the
  article uses.

## What is formalized, and conventions

All the steps above are formalized, from the definitions of Mathlib. Theorem 2 of the article, on discrete base spaces, and
its corollaries on von Neumann algebras are not.

- **Group.** $\Gamma$ is a countable group without topology, in the universe `Type`. Every countable group is isomorphic to
  one of these.
- **Amenability.** `Amenable Γ` says that there is a finitely additive probability, defined on all subsets of $\Gamma$ and
  invariant under left translations. Mathlib does not define amenability of groups, but its theorem `IsFoelner.amenable`
  has a conclusion of this form.
- **Action of $F_2$.** It is a homomorphism from `FreeGroup (Fin 2)` to the permutations of $[0,1]^\Gamma$. Every
  permutation is required to be measurable and to preserve the measure.
- **Orbits.** The inclusion of orbits holds for almost every point, as in the article.

| Files | Content |
|---|---|
| [Statement](GaboriauLyons/Statement.lean), [Steps](GaboriauLyons/Steps.lean) | Definitions and the statements of the steps |
| [SpectralGap](GaboriauLyons/SpectralGap.lean), [GreenFunction](GaboriauLyons/GreenFunction.lean) | Step 1 |
| [Labels](GaboriauLyons/Labels.lean), [EdgeProbabilities](GaboriauLyons/EdgeProbabilities.lean), [Bernoulli](GaboriauLyons/Bernoulli.lean) | Step 2, and mixing |
| [NonBridges](GaboriauLyons/NonBridges.lean) | Step 3 |
| [Matching](GaboriauLyons/Matching.lean) | Step 4 |
| [Median](GaboriauLyons/Median.lean), [PiecewiseEquiv](GaboriauLyons/PiecewiseEquiv.lean), [TowerStep](GaboriauLyons/TowerStep.lean), [TowerChain](GaboriauLyons/TowerChain.lean), [TowerErgodic](GaboriauLyons/TowerErgodic.lean), [Tower](GaboriauLyons/Tower.lean) | Step 5 |
| [GreedyMatching](GaboriauLyons/GreedyMatching.lean), [FreeWords](GaboriauLyons/FreeWords.lean), [FreeAction](GaboriauLyons/FreeAction.lean) | Step 6 |
| [Lifting](GaboriauLyons/Lifting.lean), [Assembly](GaboriauLyons/Assembly.lean), [Main](GaboriauLyons/Main.lean) | Step 7 and the two forms of the theorem |

## Related formalizations

All the Lean files were written for this project. On 30 December 2026 we searched ATLAS, formal-papers, openai/math,
open-math-agents, the Palomar registry, a mirror of the Archive of Formal Proofs, and code on GitHub in Lean, Isabelle and
Rocq, by terms. We did not find a formalization of this theorem. The search was limited, and we claim no priority. We did
not use code from the following projects.

- [BernoulliFactor](https://github.com/facebookresearch/atlas-lean/tree/708a927117120ecc5610bfd3adc584d71075c265/library/MathlibExt/Dynamics/BernoulliFactor),
  in ATLAS, serves to prove
  [another theorem](https://github.com/facebookresearch/atlas-lean/blob/708a927117120ecc5610bfd3adc584d71075c265/library/MathlibExt/Dynamics/BernoulliShiftFactorNonamenableAMR11Problem0034.lean):
  for a countable nonamenable group $\Gamma$, the Bernoulli shift $\{0,1\}^\Gamma$ factors onto $\{0,1,2\}^\Gamma$. Its
  technique is close to steps 1 to 4. It takes random edges on the group, bounds the closed words with a spectral gap,
  counts the bridges, and matches points with them equivariantly by ergodicity. We did not find there the ergodic
  transformation of step 5 or an action of $F_2$.
- [1306.0303-minimal-spanning-forests](https://github.com/andreasthom/lean/tree/99b7fdf0365bcfe163d701398fb4c6cb0d5f965f/1306.0303-minimal-spanning-forests),
  by Andreas Thom, formalizes his article cited above.

- [connes-stormer-shifts-f-invariant](https://github.com/shlyakhtenko/connes-stormer-shifts-f-invariant/blob/f6a2834a4728babf71684744e847b050ea88df6c/Entropy/External/GaboriauLyons.lean),
  by Dima Shlyakhtenko, takes a consequence of the theorem as an explicit hypothesis. Its structure `GaboriauLyonsInput` is
  a probability law on the maps $F_2\to\Gamma$, invariant under change of root, whose samples are almost surely injective
  and send the identity to the identity. The file
  constructs it when $F_2$ embeds in $\Gamma$, and the general nonamenable cases of that project assume it. We
  do not derive that structure here.
- [Kesten's criterion](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/GroupTheory/Amenable/Kesten.lean)
  in formal-papers, stated with Følner sets.
- [treeable-not-strongly-treeable](https://github.com/SauersML/group-approximation/tree/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/palomar-packages/treeable-not-strongly-treeable)
  in group-approximation has graphings, treeings and cost.

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux, run the following commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholders in `Challenge.lean` mark the statements to compare. The solution uses only `propext`,
`Classical.choice` and `Quot.sound`. The [repository license](../LICENSE) is Apache-2.0.

The project is AI-assisted, as recorded in the metadata.
