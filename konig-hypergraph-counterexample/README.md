# Counterexamples to a conjecture on the Kőnig property of infinite hypergraphs

A hypergraph has the *Kőnig property* if it has a matching $M$ and a set of vertices $A\subseteq\bigcup M$
that meets every hyperedge and contains exactly one vertex of each member of $M$. Gollin and Heuer
([arXiv:1909.08373v3](https://arxiv.org/abs/1909.08373v3), Conjecture 6.3) conjectured:

> Let $H=(V,E)$ be a hypergraph with only finite hyperedges. Suppose that every finite $F\subseteq E$ lies
> in a finite $F'\subseteq E$ such that $(V,F')$ has the Kőnig property. Then $H$ has the Kőnig property.

This project proves in Lean that the conjecture is false, even for hypergraphs in which every hyperedge has
exactly three vertices.

[The statements](Challenge.lean) use only Mathlib. Five theorems are compared:

- `H1_counterexample`: the hypergraph $H_1$ of Hollom and Randall Shaw, whose hyperedges have at most three
  vertices, satisfies the hypothesis but does not have the Kőnig property.
- `exists_uniform_counterexample`: some hypergraph whose hyperedges all have exactly three vertices does the
  same. The proof fills the hyperedges of $H_1$ with new vertices.
- `not_conjecture63`: Conjecture 6.3 is false.
- `ak_counterexample`: a simpler counterexample, with hyperedges of unbounded size. It is the hypergraph
  $H_1^*$ of Ahlswede and Khachatrian: the vertices are the positive integers and the hyperedges are the finite
  sets $e$ with $|e|=\min e$.
- `regular_bipartite`: a [special case](#a-special-case-of-the-infinite-lucchesiyounger-conjecture) of the
  infinite Lucchesi–Younger conjecture.

## The hypergraph $H_1$

Each hyperedge $e=\{v_0<\dots<v_{k-1}\}$ of $H_1^*$ is replaced by a gadget. It has $2k-2$ new vertices $L_j,R_j$
($0\le j<k-1$), used only for this $e$, and the following edges:

- the inner edges $I_j=\{L_j,R_j\}$, for $0\le j<k-1$;
- the outer edges $O_j=\{v_j,L_j,R_{j-1}\}$, for $0\le j<k$, without $R_{j-1}$ if $j=0$ and without $L_j$ if
  $j=k-1$.

Gadgets of different hyperedges can share only the vertices $v_j$. The article numbers the vertices of $e$ in
an arbitrary order, and here the order is increasing. Its $v_{j+1}^+$ and $v_{j+2}^-$ are $L_j$ and $R_j$.

## What remains open

The counterexamples do not decide the other conjectures of the paper.

- **Conjecture 1.3**, the infinite Lucchesi–Younger conjecture. The paper derives it from Conjecture 6.3, so
  that derivation no longer applies. We do not know whether Conjecture 6.3 holds for the hypergraphs of
  dibonds used there. The conjecture itself is not refuted, and neither is Conjecture 1.5, its version with
  nested dicuts.
- **Conjecture 6.2** requires every finite subhypergraph to have the Kőnig property. None of these hypergraphs
  satisfies that hypothesis. In $H_1$, take the gadgets of $\{2,3\}$ and $\{2,4\}$ and the edges $O_0,I_0,O_1$
  of the gadget of $\{3,4,5\}$. These nine edges form a cycle in which each vertex lies in at most two edges.
  A cover therefore needs at least five vertices, while a matching has at most four members. Filling the
  edges with new vertices does not change this. In $H_1^*$, the hyperedges inside $\{1,\dots,5\}$ are $\{1\}$,
  $\{2,3\}$, $\{2,4\}$, $\{2,5\}$ and $\{3,4,5\}$: a cover needs three vertices, and a matching has at most two
  members. These remarks are not part of the Lean proof.

## What was already known

When all hyperedges are finite, the matching $M$ in the definition of the Kőnig property is strongly maximal.
A hypergraph with finite hyperedges and no strongly maximal matching therefore lacks the Kőnig property. This
half of the refutation follows in one step from earlier work:

- [Ahlswede and Khachatrian](https://doi.org/10.1016/0012-365X(95)00243-P) (1996) introduced $H_1^*$ and proved
  that it has no strongly maximal matching, against a conjecture of Aharoni.
- [Hollom and Randall Shaw](https://doi.org/10.37236/14948) (2026) introduced the gadget and $H_1$, and proved
  that $H_1$ has no strongly maximal matching. They also gave the filling with new vertices that makes it
  3-uniform. They add a vertex to each edge of size two; here the edge $\{1\}$ also receives two.
- TheWaler formalized their argument in Lean in
  [open-math-agents, pull request 8237](https://github.com/lefttosolve2/open-math-agents/pull/8237), for the version of
  $H_1$ built from the sets with minimum at least three.

[Kaufmann and van der Zypen](https://arxiv.org/abs/2406.12540) (2024) answer the original question of Aharoni,
in which every finite subhypergraph has the Kőnig property and hyperedges may be infinite. Their
counterexample uses the cofinite subsets of a countable set. Gollin and Heuer give another one in their paper.
Conjecture 6.3 allows only finite hyperedges, so these examples do not apply to it.

What this project adds is the verification that these hypergraphs satisfy the hypothesis of Conjecture 6.3,
the connection with that conjecture, and a formal proof of the whole refutation. The proof that the Kőnig
property fails is direct and does not use strongly maximal matchings. In a limited search we did not find an
earlier refutation of Conjecture 6.3. We claim no priority. The search is described in the
[metadata](formalization.yaml).

## Proof of the refutation

The proof for $H_1^*$ is in [Counterexample](KonigHypergraph/Counterexample.lean), the one for $H_1$ in
[Bounded](KonigHypergraph/Bounded.lean), and the filling in [Uniform](KonigHypergraph/Uniform.lean).

**The hypothesis holds.** For $i\le n$ let $E_i=\{i\}\cup B_i$, where the sets $B_i$ are pairwise disjoint,
$|B_i|=i-1$, and all their elements are larger than $n$. Then $E_i$ is a hyperedge of $H_1^*$.

- *In $H_1^*$.* Let $F$ be a finite set of hyperedges, all inside $\{1,\dots,n\}$. Take
  $F'=F\cup\{E_1,\dots,E_n\}$, $M=\{E_1,\dots,E_n\}$ and $A=\{1,\dots,n\}$. Every hyperedge in $F'$ meets $A$,
  and $E_i\cap A=\{i\}$.
- *In $H_1$.* Let $F$ be a finite set of hyperedges, contained in the gadgets of a finite set $T$ of hyperedges
  of $H_1^*$ inside $\{1,\dots,n\}$. Let $F'$ consist of the gadgets of $T$ and of $E_1,\dots,E_n$. Take as $M$ the
  outer edges for $E_1,\dots,E_n$ and the inner edges for the other members of $T$. Take as $A$ the set
  $\{1,\dots,n\}$ with all the vertices $R_j$ of these gadgets.

**The Kőnig property fails in $H_1^*$.** Suppose that $M$ and $A$ witness it. Every infinite set of positive
integers contains a hyperedge, so the complement $W$ of $A$ is finite. A member $E$ of $M$ has one element in
$A$ and the others in $W$, so $\min E=|E|\le|W|+1$. Disjoint sets have different minima, so $M$ is finite.
Since $A\subseteq\bigcup M$ and each member of $M$ has one element in $A$, the set $A$ is finite as well. Then $A$
and its complement are both finite, which is impossible.

**It also fails in $H_1$.** Suppose that $M$ and $A$ witness it. Call $e$ *selected* if all the outer edges of
its gadget are in $M$. Following the gadget from one edge to the next gives two facts:

- if an outer edge $O_j$ is in $M$ and $v_j\in A$, then $e$ is selected and $v_j$ is its only element in $A$;
- if no element of $e$ is in $A$, then $e$ is selected.

Two different selected sets are disjoint. An infinite set of positive integers contains two different
hyperedges of $H_1^*$ with a common element, so by the second fact only finitely many positive integers are
outside $A$. By the first fact, each positive integer in $A$ is the only element in $A$ of some selected set.
The sizes of these sets are bounded as before, and selected sets of the same size have the same minimum, so
they are equal. Hence $A$ contains finitely many positive integers, which is impossible.

**Filling.** The pair $(M,A)$ also works after the hyperedges are filled. Conversely, in an optimal pair of
the filled hypergraph, each new vertex in $A$ can be replaced by an original vertex of its hyperedge.

## A special case of the infinite Lucchesi–Younger conjecture

Conjecture 1.3 of the same paper says that every weakly connected digraph has an *optimal pair*: a set of
pairwise disjoint finite dicuts, and a set of edges that meets every nonempty finite dicut, lies in the union
of the chosen dicuts and has exactly one edge in each of them. `regular_bipartite` proves the following
case, with a *nested* optimal pair, so it is also a case of Conjecture 1.5, which asks for the dicuts to be
pairwise nested.

> Let $G$ be a connected $d$-regular bipartite multigraph, with $d\ge1$, that is finite or has exactly one
> end. Direct all its edges from one side $A$ to the other. Then every perfect matching forms an optimal pair
> with the stars of the vertices of $A$. These stars are pairwise nested, and the edges of $G$ can be
> partitioned into $d$ perfect matchings.

The proof is in [Regular](KonigHypergraph/Regular.lean). With at most one end, every finite cut has a finite
side, and counting edges on that side shows that a finite dicut $B$ has exactly $|B|/d$ edges in each perfect
matching. The perfect matchings come from the theorems of Hall and Cantor–Bernstein. For finite digraphs the
fact that each perfect matching meets every dicut is known; see p. 12 of the
[thesis of Zlatin](https://mzlatin.github.io/mzlatin%20thesis.pdf). The partition into perfect matchings also
follows from Corollary 6.4 of [Gollin, Heuer and Stavropoulos](https://arxiv.org/abs/2109.03518), on disjoint
sets of edges that meet all dicuts of minimum size. We found no earlier statement of this case in a limited
search. It is a short consequence of standard facts.

[Grid](KonigHypergraph/Grid.lean) checks that the square grid $\mathbb Z^2$, directed from the even vertices to
the odd ones, satisfies the hypotheses with $d=4$. By an argument that is not formalized, the grid satisfies
none of the conditions (i)–(vi) of Theorem 1.7 of Gollin and Heuer.

## Conventions

- **Hypergraphs.** `Hypergraph` is the structure of Mathlib: a set of vertices and a set of hyperedges contained
  in it. The paper does not mention the empty hyperedge, and we do not exclude it. The counterexamples have no
  empty hyperedge.
- **The hypergraph $(V,F')$** keeps all the vertices of $H$, as in the paper. `konig_withEdges_iff_sub` shows that
  keeping only the vertices in $\bigcup F'$ gives an equivalent condition.
- **Vertices of $H_1$.** `H1` has the vertices that lie in some hyperedge. They include every positive integer.
- **Universe.** `Conjecture63` ranges over vertex types in `Type`, which is enough for a refutation.
- **Digraphs** are given by two maps from edges to vertices, so parallel edges are allowed.
- **Ends** are those of `SimpleGraph.end` in Mathlib. For connected locally finite graphs they correspond to the
  usual ends defined by rays. This remark is not part of the Lean proof.

## Related formalizations

We read the relevant statements of these files. We did not compile them, and used no code from them.

- [opg-strong-matchings-and-covers](https://github.com/lefttosolve2/open-math-agents/blob/c2d22e4976d0cdfb040e2ddba17796d9fa32bcc6/proofs/opg-strong-matchings-and-covers.lean#L46),
  by TheWaler, in open-math-agents (Apache-2.0), formalizes the argument of Hollom and Randall Shaw. It proves
  that the version of $H_1$ built from the sets with minimum at least three has no strongly maximal matching.
  Its lemma `exists_better_matching_star` gives the same for the corresponding part of $H_1^*$. It does not
  treat the Kőnig property or the hypothesis of Conjecture 6.3.
- [arXiv:2406.12540](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2406.12540/README.md),
  in formal-papers-2024, formalizes the article of Kaufmann and van der Zypen. It defines the Kőnig property
  with the same conditions as here and answers the question of Aharoni, with infinite hyperedges.

## Sources

We read the arXiv version 3 of Gollin and Heuer, the articles of Ahlswede and Khachatrian
([author's copy](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/106.pdf)) and of Hollom and Randall
Shaw, the preprint of Kaufmann and van der Zypen, and the cited passages of Zlatin's thesis and of Gollin,
Heuer and Stavropoulos. We did not read R. Aharoni,
[*Infinite matching theory*](https://doi.org/10.1016/0012-365X(91)90327-X), Discrete Math. 95 (1991), 5–22, the
source of the original question, which we cite through Gollin and Heuer.

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux, run the following
commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholders in `Challenge.lean` mark the statements to compare. The solution uses only
`propext`, `Classical.choice` and `Quot.sound`. The [repository license](../LICENSE) is Apache-2.0.

The project is AI-assisted, as recorded in the metadata.
