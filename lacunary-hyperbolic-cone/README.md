# A finitely generated group whose asymptotic cones have fundamental group $\mathbb Z$

This project is a Lean proof of a theorem of Ol'shanskii, Osin and Sapir, with an appendix by Kapovich and
Kleiner, *Lacunary hyperbolic groups*
([Geometry & Topology 13 (2009), 2051–2140](https://doi.org/10.2140/gt.2009.13.2051);
[arXiv:math/0701365v4](https://arxiv.org/abs/math/0701365v4)). It is Theorem 5.12 there, announced in the
introduction as Theorem 1.4:

> There are a finitely generated group $G$ and a scaling sequence $d$ such that, for every nonprincipal
> ultrafilter $\omega$, the asymptotic cone $\mathrm{Con}^\omega(G,d)$ is bi-Lipschitz equivalent to the
> product of a real tree and a circle. In particular its fundamental group is $\mathbb Z$.

(This is our paraphrase.) The theorem answers a question of Gromov, Problem 1.3 of the paper: is the fundamental
group of an asymptotic cone of a finitely generated group always trivial or of cardinality continuum? The
question comes from *Asymptotic invariants of infinite groups* (Geometric group theory, Vol. 2, London Math. Soc.
Lecture Note Ser. 182, Cambridge Univ. Press, 1993).

The theorem and the main ideas of the proof are due to Ol'shanskii, Osin and Sapir. The numbers of the statements
are the same in the published article and in the arXiv version 4.

## Statements

[The statements](Challenge.lean) use only Mathlib. Two theorems are compared:

- `exists_asymptoticCone_tree_prod_circle`: there are a group with two generators and a nondecreasing sequence of
  positive reals $d_n\to\infty$ such that, for every nonprincipal ultrafilter, the asymptotic cone exists, is
  bi-Lipschitz equivalent to the product of a real tree with more than one point and a circle, and has
  fundamental group $\mathbb Z$ at every base point.
- `gromov_problem`: for the same kind of group and sequence, the fundamental group of the cone is countably
  infinite.

## Outline of the proof

For words $R_0,R_1,\dots$ in two letters and integers $k_n\ge 2$, let
$$H=\langle a,b\mid R_n\rangle,\qquad G=\langle a,b\mid [R_n,a]=[R_n,b]=1,\ R_n^{k_n}=1\rangle .$$
The kernel $N$ of $G\to H$ is central. Write $r_n=|R_n|$ and take the scale $d_n=k_nr_n$. The steps are stated in
[Assembly](LacunaryHyperbolicCone/Assembly.lean), which deduces the theorem from them.

1. **The relators** ([Relators](LacunaryHyperbolicCone/Relators.lean),
   [ExplicitFamily](LacunaryHyperbolicCone/ExplicitFamily.lean)). We take $R_n=\prod_{j<100}ab^{m_n+j}$ and
   $k_n=n+2$, where $m_n$ grows recursively. The family satisfies the classical condition $C'(1/24)$ and
   $\sum_{i<n}k_ir_i=o(r_n)$, so $d_n=o(r_{n+1})$.
2. **Cells in the Cayley graph of $H$** ([Presentation](LacunaryHyperbolicCone/Presentation.lean),
   [CellSystem](LacunaryHyperbolicCone/CellSystem.lean), [CayleyCells](LacunaryHyperbolicCone/CayleyCells.lean),
   [Bridge](LacunaryHyperbolicCone/Bridge.lean)). Greendlinger's lemma and the convexity of relators, from the
   adapted files described below, are stated for the cycles of the relators in the Cayley graph.
3. **Lengths of powers in $G$**, Lemma 5.10 ([Charge](LacunaryHyperbolicCone/Charge.lean),
   [FoxBoundary](LacunaryHyperbolicCone/FoxBoundary.lean),
   [WeightedArea](LacunaryHyperbolicCone/WeightedArea.lean),
   [Shortening](LacunaryHyperbolicCone/Shortening.lean),
   [LengthComparison](LacunaryHyperbolicCone/LengthComparison.lean)). A signed combination of cells has total
   length at most $24/10$ times the norm of its boundary. This bounds the number of relators, counted with sign,
   in a product of conjugates. A subword of $R_n^{k_n}$ of at most half its length is then at most $8$ times as
   long as any word with the same value in $G$.
4. **Local hyperbolicity of $H$**
   ([ThinTrianglesStatement](LacunaryHyperbolicCone/ThinTrianglesStatement.lean),
   [ThinTriangles](LacunaryHyperbolicCone/ThinTriangles.lean),
   [FourPointThin](LacunaryHyperbolicCone/FourPointThin.lean),
   [Hyperbolicity](LacunaryHyperbolicCone/Hyperbolicity.lean)). Geodesic triangles with vertices in the ball of
   radius $r_{n+1}/20$ are $r_n$-thin, which gives the four-point inequality with error $10r_n=o(d_n)$.
5. **The cone of $H$** ([Ultralimit](LacunaryHyperbolicCone/Ultralimit.lean),
   [ConeSteps](LacunaryHyperbolicCone/ConeSteps.lean),
   [ConeNontrivial](LacunaryHyperbolicCone/ConeNontrivial.lean)). It is complete and geodesic and satisfies the
   four-point condition without error, so it is a real tree. It has more than one point because $H$ is unbounded.
6. **The product**, Theorem 5.6 ([TreeSection](LacunaryHyperbolicCone/TreeSection.lean),
   [CentralExtension](LacunaryHyperbolicCone/CentralExtension.lean)). The map from the cone of $G$ to the cone of
   $H$ has an isometric section, and the cone of $G$ is bi-Lipschitz equivalent to the product of the cones of
   $H$ and $N$, where $N$ has the metric induced from $G$.
7. **The circle** ([CentralCircle](LacunaryHyperbolicCone/CentralCircle.lean)). An element of $N$ of length
   $O(d_n)$ is a power $R_n^z$ up to an error $o(d_n)$, and the length of $R_n^z$ is comparable with $d_n$ times
   the distance from $z/k_n$ to the nearest integer. The cone of $N$ is therefore bi-Lipschitz equivalent to
   $\mathbb R/\mathbb Z$.
8. **The fundamental group** ([TreeCirclePi](LacunaryHyperbolicCone/TreeCirclePi.lean)). A real tree contracts
   along geodesics, and Mathlib has the fundamental group of the circle.

[Statement](LacunaryHyperbolicCone/Statement.lean) has the definitions of the statements,
[Realizations](LacunaryHyperbolicCone/Realizations.lean) shows that the conclusion does not depend on the
realization of the cone, and [Main](LacunaryHyperbolicCone/Main.lean) puts the steps together.

## Differences from the text of the article

**Another route to the tree.** The article takes the relators from its Section 4, on graded small cancellation,
and obtains the tree from the description of cones given there. Here a classical $C'(1/24)$ family is enough, and
the tree comes from step 4. The area of diagrams (Lemma 3.8) is replaced by the area of signed combinations of
cells in step 3. The appendix of Kapovich and Kleiner, on finitely presented groups, is not used.

**Steps written out.** In five places of Section 5 the formalization, according to our reading, needed more detail
than the text gives or a different argument. In each case we completed the step, and the statement of the theorem
is unchanged.

| Place | In the text | In the formalization |
|---|---|---|
| Theorem 5.2(d) | Two sequences for points of one fibre are compared by an element of $N$ | One representative is first corrected by a short lift, as in the proof of 5.2(b), so that the quotient lies in $N$ |
| Proposition 5.3 | The section is extended by transfinite induction | Zorn's lemma is applied, and completeness of the cone shows that the image of a maximal partial section is closed |
| Lemma 5.10 | Cells along the periodic word are removed from a diagram | The relators are counted with sign modulo $k_n$, and the word is completed to the nearest power of $R_n$, which also covers cells at its ends |
| Theorem 5.12, index of the relator | The equality $j(n)=n$ is deduced from $r_{j(n)}=\Theta(d_n)$; since $d_n=k_nr_n$, it is the length of the power of $R_n$, not $r_n$, that is comparable with $d_n$ | Indices larger than $n$ are excluded by length, and the contribution of the smaller ones is $o(d_n)$ |
| Theorem 5.12, range of the exponent | The range of the exponent is given in terms of $k_n$ | Each exponent of $R_j$ is reduced modulo its own $k_j$ |

## What is formalized, and conventions

All the steps of the outline are formalized, including the results on small cancellation.

- **Metric.** $G$ has the word metric $|g^{-1}h|$ of its two generators, which is that of Mathlib.
- **Scaling sequence.** It is positive, nondecreasing and tends to infinity, as in Section 2.3 of the article.
- **Cone.** `AsymptoticCone` specifies the cone by its points, a surjection from the bounded sequences, and the
  limit of the rescaled distances. The theorems state that a realization exists and that the conclusion holds for
  every one. Any two are isometric by a unique isometry compatible with the projections (`cone_unique`). The base
  point is the identity. Sequences are bounded for almost all $n$ with respect to the ultrafilter, and this gives
  the same points as boundedness for all $n$ (`bounded_everywhere`).
- **Real trees** are geodesic spaces with the four-point condition. The equivalence with the definition by
  unique arcs is standard and is not part of this package; Tau Ceti has a proof (see below). The tree is
  required to have more than one point, which the article does not say explicitly.
- **Product and circle.** The metric on the product is the sum of the two metrics, and the circle is
  $\mathbb R/\mathbb Z$, of length $1$.

## Adapted code

The ten files in [SmallCancellation](LacunaryHyperbolicCone/SmallCancellation) are adapted copies of code by other
authors, under the Apache License 2.0. Only the declarations needed here are kept. Each file has a notice with its
authors, the original commit and path, and the changes.

- `PermCycles`, `CombMap`, `MapSurgery`, `GraphicalPres`, `ThetaDiagram`, `DiagramReduce`, `MapCurvature`,
  `Greendlinger` and `RelatorConvex` come from
  [formal-papers](https://github.com/google-deepmind/formal-papers/tree/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/GroupTheory/AsymptoticRigidity/OsajdaGroup),
  by The Formal Papers Authors. They contain graphical presentations, reduced diagrams, Greendlinger's lemma and
  the convexity of relators.
- `FreeGroupConj` comes from
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/addc90d241877d5c6b91cbe09b4d502bc85bd91c/TauCeti/GroupTheory/FreeGroup),
  by The Tau Ceti contributors. It contains facts on conjugacy and cyclic rotation in free groups.

The other files were written for this project.

## Related formalizations

We searched Mathlib, formal-papers, Tau Ceti, cslib-frontier, open-math-agents, the openai/math repository,
Palomar, the Archive of Formal Proofs, the Rocq package index and GitHub, by terms, and did not find a
formalization of this theorem. The search was limited, and we claim no priority. These projects are the closest
ones we found. We did not use code from them, apart from the files listed above.

- [mo-162259](https://github.com/lefttosolve2/open-math-agents/blob/7b9ba4779be0aa3b3f6973774eaacc742f3f4f23/proofs/mo-162259.lean),
  in open-math-agents, defines asymptotic cones of presented groups and studies groups with simply connected cones.
- [arXiv:2204.09373](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d33/arxiv/2204.09373/Papers/arxiv_2204_09373/AsymptoticCone.lean),
  in formal-papers-2022, constructs asymptotic cones for bi-invariant norms.
- formal-papers also has
  [real trees](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Analysis/MetricGraph/RealTree.lean),
  with their contractibility, and
  [tree-graded spaces](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Geometry/Metric/TreeGraded/Defs.lean).
- Tau Ceti also has
  [real trees](https://github.com/TauCetiProject/TauCeti/blob/addc90d241877d5c6b91cbe09b4d502bc85bd91c/TauCeti/Topology/MetricSpace/RealTree/FourPoint.lean),
  with the equivalence, for nonempty geodesic spaces, between its definition by unique geodesics and arcs and
  the four-point condition.

## Sources

We read Sections 3.1, 3.2 and 5.1, Section 5.2 up to Theorem 5.6, Lemma 5.10 and Theorem 5.12, and the
definitions of cones in Section 2.3, in the arXiv version 4. From Section 4 and the appendix we used only the
statements to which this package refers. We compared the numbering and the passages on which this package
comments with the published article. We know Gromov's question through the article of Ol'shanskii, Osin and
Sapir and did not read the original.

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
