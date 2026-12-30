# Special cases of a conjecture on the Kőnig property of infinite hypergraphs

A hypergraph has the *Kőnig property* if it has a matching $M$ and a set of vertices $A\subseteq\bigcup M$
that meets every hyperedge and contains exactly one vertex of each member of $M$. Conjecture 6.2 of Gollin
and Heuer ([J. Graph Theory 98 (2021), 27–48](https://doi.org/10.1002/jgt.22680);
[arXiv:1909.08373v3](https://arxiv.org/abs/1909.08373v3)) states:

> Let $H$ be a hypergraph of finite character and suppose that every finite subhypergraph of $H$ has the Kőnig
> property. Then $H$ has the Kőnig property.

Here *finite character* means that every hyperedge is finite.

This project proves three special cases in Lean. The general conjecture is not settled here.

## Statements

[The statements](Challenge.lean) use only Mathlib. Six theorems are compared. The first three concern
orders and graphs of any cardinality:

- `exists_chain_antichain_partition`: if every element of a partial order lies in finitely many maximal
  antichains, there are a chain $C$ and a partition of the order into antichains, each with exactly one
  element of $C$.
- `exists_antichain_chain_partition`: the same with chains and antichains exchanged.
- `exists_indepSet_clique_partition`: if every vertex of a chordal graph lies in finitely many maximal
  cliques, there are an independent set $I$ and a partition of the vertices into cliques, each with exactly
  one vertex of $I$.

The antichains, chains and cliques may be infinite, and the number of maximal ones may depend on the element.
The other three theorems prove Conjecture 6.2 under a condition on the *intersection graph*, whose vertices
are the hyperedges and in which two different hyperedges are adjacent when they have a common vertex:

- `konig_of_incomparability`: it is the incomparability graph of a partial order;
- `konig_of_comparability`: it is the comparability graph of a partial order;
- `konig_of_chordal`: it is chordal, that is, it has no induced cycle of length at least four.

In the first two, the partial order on the hyperedges is an arbitrary order `o`, given explicitly and written
`o.le`. It is not inclusion, which is what `≤` would mean between sets.

## What was already known

**The conjecture.** Gollin and Heuer prove the cases where the hypergraph has a finite cover or is locally
finite (Lemmas 6.5 and 6.6, stated under the weaker premise of their Conjecture 6.3). Conjecture 6.3 itself is
false, as shown in the [companion project](../konig-hypergraph-counterexample). That refutation does not affect
these two lemmas and does not settle Conjecture 6.2.

Under the hypothesis of Conjecture 6.2, an infinite set of pairwise intersecting hyperedges has a common vertex.
The locally finite hypergraphs are therefore those whose intersection graph has no infinite clique, and the three
cases above say more than Lemma 6.6 only when there is an infinite clique. For instance, the disjoint union of
infinitely many infinite stars satisfies the hypotheses of all three cases, but it is not locally finite and has
no finite cover. These remarks are not part of the Lean proof.

**Orders.** [Zaguia](https://arxiv.org/abs/2303.01689v1) (Theorem 4; see also
[Discrete Math. 347 (2024), 114139](https://doi.org/10.1016/j.disc.2024.114139)) proved that a poset in which
every element is incomparable to only finitely many others has a chain meeting every part of some partition
into antichains. This covers the first theorem when there are no infinite antichains. The theorem here
assumes only that every element lies in finitely many maximal antichains, so infinite antichains are allowed.
The reduction to connected incomparability graphs is the folklore decomposition recorded there.

**Orders, dual form.** Aharoni and Korman ([Order 9 (1992), 245–253](https://doi.org/10.1007/BF00383948))
proved that a poset with no infinite chains has a partition into chains and an antichain meeting all of them,
and conjectured the version with chains and antichains exchanged. Their theorem covers the second theorem when
there are no infinite chains. The theorem here allows infinite chains, but requires every element to lie in
finitely many maximal chains. Aharoni and Berger
([Discrete Math. 311 (2011), 1518–1522](https://doi.org/10.1016/j.disc.2010.12.023)) study strongly maximal
antichains in countable posets. The proof here does not use their result.

**The Aharoni–Korman conjecture.** Hollom ([arXiv:2411.16844](https://arxiv.org/abs/2411.16844v5);
[Israel J. Math., 2026](https://doi.org/10.1007/s11856-026-2940-5)) refuted it. His poset does not satisfy the
hypothesis used here: some of its elements lie in infinitely many maximal antichains. In
[arXiv:2607.02500](https://arxiv.org/abs/2607.02500v2) he proves the same conclusion for a broad class of
countable posets without infinite antichains.

**Chordal graphs.** Aharoni and Loebl
([Israel J. Math. 90 (1995), 81–91](https://doi.org/10.1007/BF02783207)) proved that chordal graphs and their
complements are strongly perfect when they have no infinite independent set. After passing to complements, this
concerns graphs with no infinite clique, and it covers the third theorem in that case. The theorem here allows
infinite cliques and bounds the number of maximal cliques through each vertex by a finite number depending on
the vertex.

**Clique trees.** The tree structure behind the chordal case is known. Chudnovsky, Nguyen, Scott and Seymour
([arXiv:2506.03603](https://arxiv.org/abs/2506.03603v1), Theorem 1.1) show that a family of finite sets with the
finite Helly property and a chordal intersection graph can be represented by subtrees of a tree, and Pitz, Real
and Schaut ([arXiv:2603.24305](https://arxiv.org/abs/2603.24305v1), Theorem 1.2) show that chordal graphs
without a strict comb of cliques have tree-decompositions into maximal cliques. Earlier results are due to
[Halin](https://doi.org/10.1016/S0195-6698(84)80014-1) (1984),
[Kříž and Thomas](https://doi.org/10.1016/0012-365X(90)90150-G) (1990), and
[Hofer-Temmel and Lehner](https://doi.org/10.37236/3928) (2018). This package gives a self-contained proof and
derives the Kőnig property from it.

We did not find the three theorems on orders and graphs, or the three cases of Conjecture 6.2, stated in the
literature we searched, and we do not know of an earlier proof. The search was limited, and we claim no priority.
It is described in the [metadata](formalization.yaml).

## Ideas of the proofs

**Orders** ([Basic](KonigCases/Basic.lean), [Levels](KonigCases/Levels.lean),
[Windows](KonigCases/Windows.lean), [Substitution](KonigCases/Substitution.lean),
[States](KonigCases/States.lean), [StronglyMaximal](KonigCases/StronglyMaximal.lean)). The hypothesis has two
consequences. The chains of elements incomparable with a given $x$ have bounded size, because two elements of a
chain cannot lie in one antichain. Also, there are no two infinite antichains $u_1,u_2,\dots$ and
$v_1,v_2,\dots$ with $u_n<v_n$ for all $n$ and $u_n$ incomparable with $v_m$ for $n<m$, nor the same with
$u_n>v_n$: otherwise the antichains $\{u_1,\dots,u_t,v_{t+1},v_{t+2},\dots\}$ would extend to infinitely many
maximal antichains through $u_1$.

A chain $C$ is *strongly maximal* if replacing a finite part of it never gives a chain with more elements. Such
a chain is found first when the incomparability graph is connected. The order is then exhausted by convex sets
with bounded chains, called windows here, and each window has a chain of maximum size. The chain $C$ is built
from finite segments, each contained in a maximum chain of infinitely many windows. If the next elements of
these chains are all different, they form an antichain, and the two consequences above allow one of them to
replace the others in infinitely many windows. In general the components of the incomparability graph are
linearly ordered, and the chains of the components are joined.

Given $C$, each $x$ is assigned an element of $C$ that is equal to $x$ or incomparable with it. There are
finitely many choices, so by compactness it is enough to treat finite sets, where the assignment is given by the
heights of the elements, as in the usual proof of the theorem of Mirsky
([Amer. Math. Monthly 78 (1971), 876–877](https://doi.org/10.1080/00029890.1971.11992886)). The elements with the
same image form an antichain.

**Orders, dual form** ([Dilworth](KonigCases/Dilworth.lean), [MaxChains](KonigCases/MaxChains.lean)). For each
$x$ consider the finite set of maximal chains through $x$. It is enough to treat the elements for which this set
is minimal by inclusion, one for each set. By splicing maximal chains at common elements, each maximal chain
contains finitely many of them. The antichain and the maximal chains that cover the order are then given by
Dilworth's theorem for finite orders and compactness. Dilworth's theorem is proved by the short induction usually
attributed to Galvin ([Amer. Math. Monthly 101 (1994), 352–353](https://doi.org/10.1080/00029890.1994.11996954)).

**Chordal graphs** ([Simplicial](KonigCases/Simplicial.lean), [CliqueTree](KonigCases/CliqueTree.lean),
[Subtrees](KonigCases/Subtrees.lean), [Chordal](KonigCases/Chordal.lean)). The existence of a simplicial vertex
in every nonempty finite chordal graph is due to Dirac
([Abh. Math. Sem. Univ. Hamburg 25 (1961), 71–76](https://doi.org/10.1007/BF02992776)). Removing simplicial
vertices one at a time gives, for finitely many vertices, a tree order on the cliques in which those through each
vertex form a subtree. Compactness gives such an order for the whole graph, and a root is chosen in each
component. The result then follows from a statement on finite subtrees of a rooted tree: there is a set of points
that meets every subtree, in which each point is the top of some subtree of the family that contains no other
point of the set. To prove it, delete a maximal set of points for which every subtree still contains what is left
of some subtree whose top is not deleted. The points and their subtrees are then chosen from the root upwards.

**Hypergraphs** ([Hypergraph](KonigCases/Hypergraph.lean), [Cases](KonigCases/Cases.lean)). The hypothesis of
Conjecture 6.2 gives the Helly property: hyperedges that meet pairwise have a common vertex. This also holds for
infinite families, because hyperedges are finite. A maximal clique of the intersection graph therefore consists
of all the hyperedges through some vertex, and each hyperedge lies in finitely many of them. The three theorems
above apply to the intersection graph. The independent set they give is the matching, and a common vertex of the
clique around each of its members gives the cover.

## What is formalized, and conventions

All the steps above are formalized, including the results of Dirac and Dilworth. The remarks marked as such and
the comparisons with other work are not. The following points differ from the papers.

- **Hypergraphs.** `Hypergraph` is the structure of Mathlib: a set of vertices and a set of hyperedges contained
  in it. The definitions are those of the
  [companion project](../konig-hypergraph-counterexample). The paper does not mention the empty hyperedge,
  and we do not exclude it. The hypothesis of Conjecture 6.2 does, because no set meets it.
- **Finite subhypergraphs** are the hypergraphs $(\bigcup F,F)$ for finite sets $F$ of hyperedges, as in the
  paper.
- **Orders and graphs.** The antichains, chains and cliques of a partition are nonempty. If the order or the
  graph is empty, so are the partition and the chain, antichain or independent set.
- **Trees** are represented by orders in which the elements below any given one form a chain.
- **Ramsey's theorem** for pairs is replaced by a nonprincipal ultrafilter on the natural numbers.
- **Perfect graphs.** The perfect graph theorem is not used.

## What remains open

We know of no proof or refutation of Conjecture 6.2 in general. Nothing in this package proves or refutes the
infinite Lucchesi–Younger conjecture (Conjecture 1.3 of the same paper).

## Related formalizations

We read the statements in Mathlib, cslib-frontier and Tau Ceti, and the public descriptions of the other
projects. We did not compile them, and used no code from them apart from Mathlib.

- Mathlib contains Hollom's refutation of the Aharoni–Korman conjecture, by Bhavik Mehta
  ([AharoniKorman](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Counterexamples/AharoniKorman.lean)).
- Finite chordal graphs, with the theorem of Dirac:
  [chordal-split-threshold-graphs](https://github.com/jtraverso/chordal-split-threshold-graphs/tree/ed65dcdc7339767d3e8e412420abbf54eae65ddb)
  and the clique trees of
  [PaperIVCliqueTree](https://github.com/LeanPool/lean-pool/blob/4f82eb743c301b39ec5e78b1d8860497b2e22cb0/LeanPool/PaperIVCliqueTree.lean),
  by Juan Pablo Traverso Gianini, and
  [cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/df1b09f737492d951c28fd8b685b3711999080ea/CslibFrontier/Foundations/Combinatorics/SimpleGraph/ChordalDiracGavrilAndLovaszPerfectGraphs.lean),
  by Samuel Schlesinger.
- Finite Dilworth theorem:
  [konig-edge-colouring](https://github.com/jtraverso/konig-edge-colouring/tree/7c60f7efb69c1747aaf39e5dfa7a89d907cd84ef),
  by Juan Pablo Traverso Gianini,
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/addc90d241877d5c6b91cbe09b4d502bc85bd91c/TauCeti/Order/Dilworth/Basic.lean),
  and [cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/df1b09f737492d951c28fd8b685b3711999080ea/CslibFrontier/Algorithms/Lean/MaxFlow/Dilworth.lean),
  by Samuel Schlesinger.
- [arXiv:2406.12540](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2406.12540/Papers/arxiv_2406_12540/Defs.lean),
  in formal-papers-2024, formalizes the article of Kaufmann and van der Zypen on the Kőnig property of hypergraphs
  that may have infinite hyperedges. We read only the description at the head of the file.

The [companion project](../konig-hypergraph-counterexample), by the same author, refutes Conjecture 6.3 and has the
same definitions of matching, cover, optimal pair, Kőnig property and finite subhypergraph.

## Sources

We read Gollin and Heuer in the arXiv version 3 and in the journal, the preprint of Zaguia, the arXiv version of
Hollom's refutation, and the articles of Chudnovsky, Nguyen, Scott and Seymour and of Pitz, Real and Schaut. We
read parts of Hollom's second article and of Hofer-Temmel and Lehner. We know the articles of Aharoni and Loebl
and of Aharoni and Berger from their abstracts, and those of Aharoni and Korman, of Halin, and of Kříž and Thomas
through the works above. For Dirac, Galvin and Mirsky we checked only the bibliographic data, and the attributions
are the usual ones.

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
