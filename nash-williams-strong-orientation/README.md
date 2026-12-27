# The strong orientation theorem of Nash-Williams

Let $G$ be a finite multigraph. Loops and parallel edges are allowed, and $G$ need not be connected.
For different vertices $x,y$ let $\lambda_G(x,y)$ be the minimum number of edges in a cut that
separates $x$ from $y$. In an orientation $D$ of $G$, let $\lambda_D(x,y)$ be the minimum number of
edges that leave a set of vertices that contains $x$ and not $y$. This project proves in Lean the
theorem of Nash-Williams (1960): $G$ has an orientation $D$ such that
$$\lambda_D(x,y)\ge\left\lfloor\tfrac12\lambda_G(x,y)\right\rfloor\quad\text{for all }x,y.$$
The same orientation serves all pairs of vertices at once.

[The statements](Challenge.lean) use Mathlib and eleven short definitions.

- `strong_orientation`, the main theorem stated above (Theorem 1 of the paper).
- `exists_optimal_odd_pairing`, the existence of an optimal odd-vertex-pairing (Theorem 2 of the
  paper), from which the main theorem follows.
- `global_orientation`, the case of one number $k$ for the whole graph: if every cut of a nonempty
  proper set of vertices has at least $2k$ edges, some orientation has at least $k$ edges leaving
  every such set.

## Relation to the global case

The global case already had Lean proofs, listed [below](#earlier-lean-proofs). It asks for the same
$k$ at every cut, so the cut with the fewest edges decides what it says. Take two disjoint cycles
joined by one edge. The graph has a cut with one edge, and the global theorem gives only $k=0$. The
local theorem gives an orientation in which any two vertices of the same cycle can be reached from
each other, because their local connectivity is two.

The mathematics is due to Nash-Williams. We did not find the local theorem, or the theorem on
odd-vertex-pairings, stated and proved in Lean elsewhere. The search was partial and is described in
the [metadata](formalization.yaml).

## Conventions

- **Graphs.** The edges form a type `E`, with functions `left right : E → V`. Parallel edges are
  different elements of `E`. An orientation is a function `o : E → Bool`: the edge `e` goes from
  `left e` to `right e` if `o e` is true, and the other way if it is false.
- **Connectivity by cuts.** Both connectivities are minimum sizes of cuts, as in the paper. By
  Menger's theorem they are also maximum numbers of edge-disjoint paths. That form is not
  formalized here.
- **Diagonal.** For $x=y$ both connectivities are $0$ by convention, and the inequality says nothing.
  The paper considers only different vertices.
- **Loops.** The paper has no loops. Here a loop is in no cut and counts twice in the degree, so it
  does not change any connectivity or the parity of any degree.
- **Disconnected graphs.** If $x$ and $y$ are in different components, $\lambda_G(x,y)=0$ and nothing
  is asked of this pair. The types `V` and `E` may be empty.
- **Rounding.** `/ 2` is the division of natural numbers, so it gives the integer part.
- **Pairings.** An odd-vertex-pairing is a partition of the vertices of odd degree into pairs. In Lean
  it is an involution `p` of `V` whose fixed points are the vertices of even degree. For a set $S$ of
  vertices, let $d(S)$ be the size of its cut and `pairCut p S` the number of pairs separated by $S$.
  The pairing is optimal if
  $$2\left\lfloor\tfrac12\lambda_G(x,y)\right\rfloor+\mathtt{pairCut}\ p\ S\le d(S)
  \quad\text{for all }S,\ x\in S,\ y\notin S.$$
  The paper defines optimal pairings by an equality and gives this form as Corollary 3D. The
  equivalence of the two forms is not stated in Lean.

## Proof outline

The proof follows the paper, and the numbers of the lemmas are those of the paper. The *reduced
degree* of $S$ is $d(S)$ minus the number of pairs separated by $S$. It is even. A set $S$ is
*feasible* if its reduced degree is at least $2\lfloor\lambda_G(x,y)/2\rfloor$ for all $x\in S$ and
$y\notin S$.

1. **From pairings to orientations** ([Augmentation](NashWilliams/Augmentation.lean),
   [Balanced](NashWilliams/Balanced.lean)). Given an optimal pairing, add an edge for each pair. All
   degrees become even, so there is an orientation in which half of the edges of each cut leave it.
   Remove the added edges. At most `pairCut p S` of them leave $S$, so at least half of the reduced
   degree of $S$ remains.
2. **Outer induction** ([Induction](NashWilliams/Induction.lean)). To find an optimal pairing, assume
   that all graphs with a smaller number of vertices plus edges have one. For a set $Y$ of vertices,
   a pairing is $Y$-optimal if the inequality holds for $x,y\in Y$. An inner induction on $|Y|$ gives
   a $Y$-optimal pairing for every $Y$. If $Y$ has at most one vertex, every odd-vertex-pairing is
   $Y$-optimal.
3. **Contraction** ([Transport](NashWilliams/Transport.lean),
   [PairingGraph](NashWilliams/PairingGraph.lean)). Let $X$ be a set of vertices with at least two
   vertices inside and two outside. Contracting each of the two sides gives two smaller graphs. Their
   optimal pairings are glued to a pairing of $G$, for which every set contained in one of the two
   sides is feasible (Lemma 13A). The cut of $X$ separates no pair if $d(X)$ is even, and one if it
   is odd.
4. **Even critical cuts** ([SpliceEven](NashWilliams/SpliceEven.lean)). If $d(X)$ is even and equal to
   $\lambda_G(x,y)$ for some $x\in X$ and $y\notin X$, the glued pairing is optimal (Lemma 8). The
   proof uses that the largest demand across a set satisfies one of two uncrossing inequalities.
5. **Deleting an edge** ([Repair](NashWilliams/Repair.lean)). Suppose that some edge joins two
   different vertices outside $Y$. If it is in an even cut that realizes $\lambda_G(x,y)$ for some
   $x,y\in Y$, step 4 applies. If not, delete it and take an optimal pairing of the rest. The parity
   changes at the two ends of the edge, and in each of five cases the pairing is repaired without
   losing $Y$-optimality (Lemmas 9, 10 and 11).
6. **Minimal cuts** ([CriticalCuts](NashWilliams/CriticalCuts.lean),
   [SpliceOdd](NashWilliams/SpliceOdd.lean)). Now no edge joins two different vertices outside $Y$.
   Let $X$ have the smallest cut among the sets that separate two vertices of $Y$. Suppose first that
   $X$ and its complement have at least two vertices. If $d(X)$ is even, step 4 applies. If it is
   odd, the glued pairing is $Y$-optimal (Lemma 13). The proof compares $S$ and $X$ through the four
   sets $S\cap X$, $S\setminus X$, $X\setminus S$ and the rest. If one of them does not meet $Y$, a
   failure would force several equalities, and moving one vertex contradicts them.
7. **Cuts of one vertex** ([Repair](NashWilliams/Repair.lean)). Otherwise $X$ or its complement is
   $\{\omega\}$, with $\omega\in Y$. By the inner induction there is a pairing that is optimal for
   $Y\setminus\{\omega\}$, and it is optimal for $Y$ (Lemma 14). Here one counts the edges at each
   vertex outside $Y$.

## Sources

C. St. J. A. Nash-Williams, *On orientations, connectivity and odd-vertex-pairings in finite graphs*,
[Canad. J. Math. 12 (1960), 555–567](https://doi.org/10.4153/CJM-1960-049-6). We read this paper
completely, and the statements and the proof come from it. We also read Section 61.3 of A. Schrijver,
*Combinatorial Optimization: Polyhedra and Efficiency*, Volume B (Springer, 2003), for comparison.

The formalization differs from the paper in these points.

- Loops are allowed. The contracted graphs keep all the edges, and those inside the contracted side
  become loops.
- The paper cites Kőnig's book for the orientation of a graph with even degrees. We prove its
  existence with Hall's theorem, from Mathlib.
- Lemma 14 of the paper is stated with optimal pairings for all proper subsets of $Y$, but its proof
  uses only $Y\setminus\{\omega\}$. Our lemma assumes only that one.

## Earlier Lean proofs

We know of three Lean proofs of the global case. We read their statements and parts of the files, did
not compile them, and used no code from them.

- [nash-williams-orientation](https://github.com/jtraverso/nash-williams-orientation/blob/3412d885cf3ba6680770cb8014df96af8fa3d042/Challenge.lean),
  by Juan Pablo Traverso Gianini, in Palomar as PALOMAR-2026-10-28-000004. Finite multigraphs without
  loops, with the hypothesis and the conclusion of `global_orientation`, and a version for simple
  graphs. According to its README, the proof uses Mader's lemma on minimally connected graphs and
  Lovász's splitting lemma.
- [XuGraph](https://github.com/wxy460/xu-graph-theory-lean/blob/a76ef040aa1bef05d30147eacfd49ba23a92296c/XuGraph/Chapter04/StrongOrientation.lean),
  by wxy460. An orientation with global arc connectivity $k$ exists if and only if the edge
  connectivity is at least $2k$. The proof prescribes the outdegrees of the vertices.
- [PaperLib](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Combinatorics/EdgeConnectivity/Orientation.lean),
  in formal-papers. The same equivalence for finite multigraphs and for simple graphs. It also proves
  a local converse: if, in an orientation, each of two vertices can still be reached from the other
  after deleting any fewer than $k$ arcs, then the two vertices are $2k$-edge-connected in the graph.
  The proof uses Mader's lemma and Lovász's splitting-off.

A related result with local connectivities is also in Lean.
[Mader.lean](https://github.com/google-deepmind/formal-papers-2025/blob/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2508.18637/Papers/arxiv_2508_18637/Mader.lean),
in formal-papers-2025, proves Mader's splitting-off theorem: in a finite multigraph without loops, if
$s$ has positive degree different from three and is an end of no cut edge, two edges at $s$ can be
split off without changing $\lambda_G(x,y)$ for any two different vertices $x,y\ne s$. That
development does not treat orientations or odd-vertex-pairings. We read the statement and its
definitions, did not compile it, and did not use it.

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
