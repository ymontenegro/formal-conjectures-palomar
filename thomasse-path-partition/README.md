# Covering a strong digraph by α − 1 disjoint paths

Let $D$ be a finite digraph and let $\alpha$ be the largest size of a set of
vertices with no arc between two of them. Gallai and Milgram proved that the
vertices of $D$ can be partitioned into $\alpha$ directed paths. Las Vergnas
conjectured that a strongly connected digraph with $\alpha\ge2$ has a spanning
arborescence with at most $\alpha-1$ leaves, which saves one path. Thomassé
[proved it](https://doi.org/10.1006/jctb.2001.2055) in 2001. This project formalizes
his proof in Lean.

[The statements](Challenge.lean) use only definitions of Mathlib.

- `arborescence`, the main theorem: a strong digraph with $\alpha\ge2$ has a
  spanning arborescence with at most $\alpha-1$ leaves.
- `path_partition`: its vertices can be partitioned into exactly $\alpha-1$
  nonempty directed paths.
- `bound_optimal`: for every $\alpha\ge1$, some strong digraph needs at least
  $\alpha-1$ leaves and at least $\alpha-1$ paths. So both bounds are optimal for
  $\alpha\ge2$. For $\alpha=1$ the lower bound is 0 and carries no information.
- `functional_digraph`, Theorem 2 of the article: a strong digraph on at least two
  vertices has a connected spanning subdigraph with all indegrees equal to one and
  at most $\alpha-1$ leaves.
- `las_vergnas_forest`, Theorem 1 of the article, due to Las Vergnas: every finite
  digraph has a spanning forest with at most $\alpha$ leaves and one prescribed
  root in each initial strong component.

The library also derives the theorems of Gallai and Milgram, of Chen and
Manalastas ($\alpha\le2$ gives a Hamiltonian path) and of Camion ($\alpha=1$ gives
a Hamiltonian circuit). See [Corollaries](ThomassePaths/Corollaries.lean).

## Proof outline

1. **Forests.** In `las_vergnas_forest`, every vertex is reachable from $R$
   (`hdom`), so `exists_forest` gives a spanning forest whose roots lie in $R$.
   If it has more than $\alpha$ leaves, there is an arc $x\to y$ between two of
   them. Attach $y$ to $x$, or delete $y$, use induction and put $y$ back. The set
   of leaves shrinks and no new root appears. `lasVergnas_reduce` repeats this
   until at most $\alpha$ leaves remain. For each $s\in R$, `IsForest.exists_root`
   gives a surviving root $r$ from which $s$ is reachable in $D$. Since $r\in R$
   and `hanti` rules out reachability between distinct members of $R$, we have
   $r=s$. Thus the roots are exactly $R$. See [Forest](ThomassePaths/Forest.lean)
   and [Corollaries](ThomassePaths/Corollaries.lean).
2. **Good paths.** A path $P$ is good if it receives an arc from a vertex $f$ in a
   terminal strong component of $D\setminus P$ and sends an arc to a vertex $g$ in
   a different initial one. There is a good path, or $D$ has a Hamiltonian circuit.
   In a longest good path, $f$ has no other out-neighbour in $D\setminus P$, since
   otherwise $P$ could be extended by $f$. See
   [GoodPath](ThomassePaths/GoodPath.lean).
3. **Saving a leaf.** Take a forest on $D\setminus P$ with at most $\alpha$ leaves,
   whose roots have in-neighbours on $P$, with $g$ among them. Joining it to $P$
   gives a connected functional digraph. The vertex $f$ was a leaf of the forest and
   is no longer one, so at most $\alpha-1$ remain. See
   [Functional](ThomassePaths/Functional.lean).
4. **Arborescence and paths.** Remove an arc of the cycle whose tail has another
   child. If there is none, the cycle is Hamiltonian and one leaf results. Then
   `IsForest.exists_paths` partitions the vertices into nonempty directed paths
   ending at leaves. Their last vertices are distinct, so there are at most
   $\alpha-1$ paths (`length_le_of_last`). If there are fewer, some path has at
   least two vertices, since the vertex counts sum to $|V|\ge\alpha$.
   `IsPathPartition.refine` splits off the first vertex of such a path as a
   singleton, leaving a nonempty directed path. The two pieces cover exactly the
   same vertices without overlap. Each split therefore adds one path while
   preserving the partition. Repeat until there are exactly $\alpha-1$ paths. See
   [Paths](ThomassePaths/Paths.lean) and [Bounds](ThomassePaths/Bounds.lean).
5. **Optimality.** The examples are stars with arcs in both directions. See
   [Optimal](ThomassePaths/Optimal.lean).

We follow the proof of Thomassé, with a reduction of forests that allows arbitrary
roots. The article chooses one root in each initial strong component, and then a
root is never the head of the arc between two leaves. With arbitrary roots this can
happen, and the root becomes a child.

## Sources and related work

The theorems and the proof are known, and we claim no priority. We read the article
of Thomassé in full, and consulted parts of the papers of Las Vergnas, of Chen and
Manalastas, and of Gallai and Milgram. We cite Camion through Thomassé. The
[metadata](formalization.yaml) gives the details.

- The theorem of Gallai and Milgram already has a
  [Lean proof](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/library/MathlibExt/Combinatorics/Digraph/GallaiMilgram.lean)
  in ATLAS. It is also the case $k=1$ of the
  [Linial–Berge inequality](https://github.com/mlelarge/linial-berge-lean/tree/8ac1f5dfd538f95d3d21225ae4dc197a442183ae)
  proved in PALOMAR-2026-12-18-000183.
- Camion's theorem already has Lean proofs in
  [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Combinatorics/Digraph/Semicomplete.lean),
  in [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/a95df791fb4503b05fe4d06415952ec2dc2634cf/TauCeti/Combinatorics/Digraph/Tournament/Camion.lean)
  and in our project on
  [Gallai's conjecture](../gallai-circuit-cover/Challenge.lean).
- That project, PALOMAR-2026-12-25-000082, covers a strong digraph by $\alpha$
  circuits that may share vertices. The result here is different, and so is the
  proof.
- Thomassé's conjecture on the length of directed paths in oriented graphs, and the
  conjecture of Las Vergnas on chromatic number and circumference, are different
  problems.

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
