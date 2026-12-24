# Gallai's conjecture on covering a strong digraph by circuits

The *stability number* $\alpha(D)$ of a digraph $D$ is the largest number of
vertices no two of which are joined by an arc. Gallai asked in 1963 whether the
vertices of every strongly connected digraph $D$ are covered by $\alpha(D)$
directed circuits. Circuits of length two are allowed, and circuits may share
vertices. Bessy and Thomassé
[proved it in 2007](https://doi.org/10.1007/s00493-007-2073-3).

This project proves three theorems, for finite digraphs on at least two
vertices. [The statements](Challenge.lean) use only definitions from Mathlib.

- `gallai_circuit_cover`: if every stable set of a strong digraph has at most
  $k$ vertices, then at most $k$ circuits cover its vertices.
- `gallai_alfa`: the same with $k=\alpha(D)$, written with Mathlib's
  independence number of the underlying graph. This is Corollary 1.1 of Bessy
  and Thomassé.
- `camion`: if any two distinct vertices of a strong digraph are joined by an
  arc, the digraph has a Hamiltonian circuit. This is Camion's theorem, the case
  $\alpha(D)=1$.

A single vertex has $\alpha=1$ and no circuit, so two vertices are needed.
Loops are allowed in the digraph and play no role in the statements.

## Proof outline

Bessy and Thomassé use cyclic orders of the vertices, the index of a circuit and
Dilworth's theorem. The proof here uses integer weights on the arcs and a
circulation of minimum weight.

1. *Coherent weights.* There are integer weights on the arcs such that every
   circuit has weight at least 1 and every arc lies in a circuit of weight
   exactly 1. Fix a circuit through each arc and take weights that minimize the
   sum of the weights of these circuits. If every circuit through an arc had
   weight at least 2, lowering the weight of that arc by 1 would contradict the
   choice. See [Weights](GallaiCircuits/Weights.lean).
2. *Duality.* Take a nonnegative integer circulation through every vertex at
   least once, with minimum weight. Its residual graph, with each vertex split
   into an entry and an exit, has no negative closed walk. Shortest distances
   there give integers $y(v)\ge 0$ whose sum is the weight of the circulation and
   whose sum over any circuit is at most the weight of that circuit. See
   [Duality](GallaiCircuits/Duality.lean).
3. *Stability.* By step 1, each $y(v)$ is 0 or 1 and no arc joins two vertices
   with $y=1$. So the weight of the circulation is the size of a stable set. See
   [Main](GallaiCircuits/Main.lean).
4. *Decomposition.* The circulation decomposes into circuits of weight at least
   1. There are at most as many as its weight, and they cover every vertex. See
   [Decomposition](GallaiCircuits/Decomposition.lean).

[Walks](GallaiCircuits/Walks.lean) extracts simple circuits from closed walks.

## Relation to published proofs

This route is not new. We found it before reading the two papers below, and then
recognized the same argument in them.

- [Charbit and Sebő](https://doi.org/10.1007/s00493-008-2197-0) prove a min-max
  theorem for circuit covers and index-bounded weightings of the vertices, and
  deduce Gallai's conjecture as in step 3. We read their
  [2006 preprint](https://www.irif.fr/~charbit/Recherche/publis/cyclicorders.pdf),
  where this is Theorem 3.3.
- [Erdős, Frank and Kun](https://arxiv.org/abs/1205.6071) deduce it, as
  Theorem 4.5, from a 1958 theorem of Gallai and a 1974 lemma of Knuth.

They work with cyclic orders or sets of arcs, that is, with weights 0 and 1, and
obtain integrality from total unimodularity or from the circulation polyhedron.
Here the weights are arbitrary integers and integrality is proved through the
residual graph. The contribution is the formalization, and we claim no priority
for the theorems or for the proof.

Camion's theorem already had a
[Lean proof](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Combinatorics/Digraph/Semicomplete.lean)
in the Formal Papers library. We include it as a corollary and did not use that
proof. The [metadata](formalization.yaml) records which sources we read and which
we cite through others.

The min-max theorem on cyclic stable sets and the other theorems of Bessy and
Thomassé are not formalized here.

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
