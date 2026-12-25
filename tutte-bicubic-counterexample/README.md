# A counterexample to Tutte's conjecture on bicubic graphs

In 1971 Tutte wrote that it is tempting to conjecture that every 3-connected
bipartite cubic graph is Hamiltonian. [The statement](Challenge.lean) says that
this is false and, more precisely, that there is a counterexample with 54
vertices. [The proof](Solution.lean) uses the graph of Ellingham and Horton.

## Background

The answer has been known since 1976 and the contribution here is the
formalization. Horton found a counterexample with 96 vertices. Smaller ones
followed, with 92, 78, 54 and 50 vertices. The graph used here is the one with 54,
published by Ellingham and Horton in [*Non-hamiltonian 3-connected cubic
bipartite graphs*](https://doi.org/10.1016/0095-8956(83)90046-1). It is not the
smallest: Brinkmann, Goedgebeur and McKay proved that [the minimum is
50](https://arxiv.org/abs/2101.00943), attained by the Georges–Kelmans graph.

The question sits next to two others. For planar cubic graphs without the
bipartite condition, Tutte refuted Tait's conjecture in 1946. For planar
bipartite cubic graphs, the same statement is Barnette's conjecture. The graph
used here has genus 4 according to Brinkmann, Goedgebeur and McKay, so it says
nothing about the planar case. Its building block is still in use: in 2026
[Jooken](https://arxiv.org/abs/2611.23018) used an 18-vertex graph from the paper of
Ellingham and Horton to answer Grötschel's 1978 question on bipartite
hypotraceable graphs.

The account above follows the 1983 article, which we read as extracted text
without its figures, together with Brinkmann, Goedgebeur and McKay, and Jooken.
The article also states that the graph is cyclically 4-edge-connected and
extends it to an infinite family; neither is formalized here. The
[metadata](formalization.yaml) says which sources were read.

## The graph

[The 81 edges](TutteBicubic/Graph.lean) are those of `EllinghamHorton54Graph` in
[SageMath](https://github.com/sagemath/sage/blob/develop/src/sage/graphs/generators/smallgraphs.py).
A separate computation found the graph isomorphic to [entry 1059 of the House of
Graphs](https://houseofgraphs.org/graphs/1059), which Brinkmann, Goedgebeur and McKay
list as the Ellingham–Horton graph on 54 vertices. The theorems do not depend on
this identification.

## Proof outline

1. A Hamiltonian cycle uses exactly two of the three edges at each vertex and
   crosses the boundary of every proper nonempty vertex set. [These
   conditions](TutteBicubic/NonHamiltonian.lean) are proved for an arbitrary
   Hamiltonian cycle.
2. Written as clauses on the 81 edges, 209 vertex conditions and 126 boundary
   conditions are contradictory. The solver CaDiCaL searched for the
   refutation, which has 361 derived clauses. [A checker](TutteBicubic/Checker.lean)
   proved correct in Lean accepts [the certificate](TutteBicubic/Certificate.lean),
   and the Lean kernel evaluates it. The solver is not trusted.
3. For 3-connectedness, each vertex $u$ comes with a numbering of $G-u$ between
   two adjacent vertices $s$ and $t$. Every other vertex has a neighbour with a
   smaller number and one with a larger number. After deleting a second vertex
   $w$, the vertices numbered below $w$ descend to $s$ and those above ascend
   to $t$. See [Connectivity](TutteBicubic/Connectivity.lean).

Ellingham and Horton argue by hand through the structure of the graph. We did not
formalize that argument, but checked by computer that our graph has the parts and
the two local properties it needs. Vertices 16–33 and 34–51 each
induce a copy of the 18-vertex block with two edges removed. Each copy is joined to
vertices 0–15 by two edges, and a Hamiltonian cycle using both must link them
inside the copy. In vertices 0–15 the cycle uses each of these two pairs of edges
entirely or not at all. In every case the pieces close up into a cycle that misses
vertices 52 and 53.

## Earlier formalization

The [formalization of Jooken's paper](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2611.23018)
defines the 18-vertex block and proves that no Hamiltonian cycle of it contains two
given edges. That is the key local step of the argument by hand. We consulted it
and use none of its code. We found no earlier Lean proof of the theorems stated
here in a limited search.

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
