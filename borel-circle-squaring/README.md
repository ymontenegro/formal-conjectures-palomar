# Borel circle squaring

Tarski asked in 1925 whether a disc can be cut into finitely many pieces that can be rearranged into a
square of the same area. Laczkovich proved in 1990 that it can, using only translations. Marks and
Unger proved in 2017 that the pieces can be Borel sets. This project proves in Lean their general
theorem:

> Let $k\ge1$ and let $A,B\subseteq\mathbb R^k$ be bounded Borel sets of equal positive Lebesgue
> measure, whose boundaries have upper Minkowski dimension less than $k$. Then $A$ can be divided into
> finitely many Borel pieces, and the pieces can be translated so that they are a partition of $B$.

[The statements](Challenge.lean) use Mathlib and three short definitions.

- `borel_equidecomposition`, the theorem stated above (Theorem 1.2 of the paper).
- `borel_circle_squaring`, the case of a closed disc and a closed square of equal area in the plane.

[Solution.lean](Solution.lean) also has `convex_equidecomposition`, the case of two bounded convex
Borel sets with interior and equal volume. It is not one of the compared statements.

## What was already in Lean

**Squaring the disc by translations, without conditions on the pieces, was already proved in Lean.**
The proof is
[Erdos1124.lean](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1124.lean)
in `plby/lean-proofs`, and
[jsp-000934-formalization](https://github.com/Drag0ndddd1118/jsp-000934-formalization/blob/14876152dac3df93afb5454f3b6493b4c9fe330c/Challenge.lean)
states the same theorem with the same definitions. There the pieces are arbitrary sets, and the
theorem is about a closed disc and a closed square centred at the origin. Here the pieces are Borel,
and the theorem holds for all pairs of sets described above, in every dimension $k\ge1$.

The mathematics is due to Marks and Unger, and their work builds on Laczkovich (1990, 1992) and on the
version of Grabowski, Máthé and Pikhurko (2017), with pieces that are both Lebesgue measurable and have
the property of Baire. Other related Lean results are listed [below](#related-lean-results). We
searched for a Lean proof of the theorem with Borel pieces and found none. The search was partial and
is described in the [metadata](formalization.yaml).

## Conventions

- **Space and measure.** $\mathbb R^k$ is `EuclideanSpace ℝ (Fin k)`, `volume` is Lebesgue measure, and
  `MeasurableSet` means Borel.
- **Equidecomposition.** The pieces are Borel sets $P_0,\dots,P_{m-1}$, pairwise disjoint, with union
  exactly $A$. Their translates $v_i+P_i$ are pairwise disjoint, with union exactly $B$. No null set is
  left out. Some pieces may be empty.
- **Dimension.** For the open $\delta$-neighbourhood $S_\delta$ of $S$, the upper Minkowski dimension is
  $$\limsup_{\delta\to0^+}\left(k-\frac{\log\operatorname{vol}(S_\delta)}{\log\delta}\right).$$
  Mathlib has no such definition. The values are extended reals, and the empty set has dimension
  $-\infty$.
- **Finite measure.** The common measure is finite because the sets are bounded.
- **Square.** `square c s` is $[c_0,c_0+s]\times[c_1,c_1+s]$. The disc has any centre and radius $r>0$, and
  the hypothesis is $s^2=\pi r^2$.

## Proof outline

The proof follows the plan of the paper, and the numbers of the lemmas are those of the paper.

1. **Passing to the torus** ([Transference](BorelCircleSquaring/Transference.lean)). A scaling sends
   both sets into a small box of the torus $\mathbb T^k$. A translation of the torus between points of
   the two images lifts to one translation of $\mathbb R^k$. The bound on the dimension becomes a bound
   $C\delta^a$, with $a>0$, for the volume of the $\delta$-neighbourhood of the boundary.
2. **Discrepancy** ([Discrepancy](BorelCircleSquaring/Discrepancy.lean)). Random vectors
   $u_1,\dots,u_d$ of the torus give an action of $\mathbb Z^d$ by translations. If $d$ is large, then for
   almost every $u$ the action is free, and every cube of side $N$ of every orbit meets $A$ in
   $N^d\operatorname{vol}(A)$ points, up to an error of at most $MN^{d-2}$ (Lemma 2.1).
3. **A real flow** ([Discrepancy](BorelCircleSquaring/Discrepancy.lean)). Averages over cubes of side
   $2^n$ give a bounded Borel flow, along the edges of the orbits, whose divergence is $1_A-1_B$
   (Lemma 4.2).
4. **A cover with separated boundaries** ([Markers](BorelCircleSquaring/Markers.lean),
   [CoverGeometry](BorelCircleSquaring/CoverGeometry.lean),
   [CoverMarkers](BorelCircleSquaring/CoverMarkers.lean),
   [CoverRecursion](BorelCircleSquaring/CoverRecursion.lean),
   [CoverBoundary](BorelCircleSquaring/CoverBoundary.lean),
   [CoverFilling](BorelCircleSquaring/CoverFilling.lean),
   [CoverMeasurability](BorelCircleSquaring/CoverMeasurability.lean),
   [CoverConnected](BorelCircleSquaring/CoverConnected.lean),
   [Cover](BorelCircleSquaring/Cover.lean)). A Borel family of finite connected regions covers every
   point of the space, and the boundaries of different regions are far apart (Theorem 5.5, due to Gao,
   Jackson, Krohne and Seward). Each region is a ball around a marker that absorbs the smaller regions
   close to it. Its holes are then filled.
5. **An integral flow** ([FiniteFlow](BorelCircleSquaring/FiniteFlow.lean),
   [PatternRounding](BorelCircleSquaring/PatternRounding.lean),
   [IntegralFlow](BorelCircleSquaring/IntegralFlow.lean)). The flow is first made integral on the
   boundaries of the regions, by circulations along triangles. What remains splits into finite pieces,
   and the integral flow theorem for finite graphs applies to each of them (Lemma 5.4).
6. **From the flow to the pieces** ([Cells](BorelCircleSquaring/Cells.lean)). The space is divided into
   large cells. The flow between two cells tells how many points of $A$ in the first are sent to points
   of $B$ in the second. The boundary of a cell is small compared with its volume, so there are enough
   points. This is a Borel bijection from $A$ to $B$ with finitely many displacements, and each
   displacement gives one piece (Section 6).
7. **Assembly** ([Torus](BorelCircleSquaring/Torus.lean), [Solution](Solution.lean)). The steps are put
   together. For the corollaries, the boundary of a bounded convex set with interior has dimension
   less than $k$.

[Basic](BorelCircleSquaring/Basic.lean) has the definitions shared by these modules.

## Sources

- A. S. Marks and S. T. Unger, *Borel circle squaring*,
  [Ann. of Math. 186 (2017), 581–605](https://annals.math.princeton.edu/2017/186-2/p04). We read the
  [arXiv version 2](https://arxiv.org/abs/1612.05833v2), of 12 June 2017. The statement and the plan of
  the proof come from it. In the
  [published version](https://annals.math.princeton.edu/wp-content/uploads/annals-v186-n2-p04-p.pdf) we
  compared only the statement of Theorem 1.2 (p. 583) and the passages discussed below.

We cite the following works through that paper. The formal proof does not use their arguments
directly.

- M. Laczkovich, *Equidecomposability and discrepancy; a solution of Tarski's circle-squaring problem*,
  [J. Reine Angew. Math. 404 (1990), 77–117](https://doi.org/10.1515/crll.1990.404.77), and
  *Decomposition of sets with small boundary*,
  [J. London Math. Soc. 46 (1992), 58–64](https://doi.org/10.1112/jlms/s2-46.1.58).
- Ł. Grabowski, A. Máthé and O. Pikhurko, *Measurable circle squaring*,
  [Ann. of Math. 185 (2017), 671–710](https://annals.math.princeton.edu/2017/185-2/p06).
  In the arXiv version we read the definition of the dimension and the discrepancy estimate.
- C. Boykin and S. Jackson for Lemma A.2, S. Gao, S. Jackson, E. Krohne and B. Seward for Theorem 5.5,
  and Á. Timár for the connectedness of boundaries.

### Differences with the paper

- **Discrepancy.** The paper cites the estimate of Laczkovich. We prove a sufficient one with a second
  moment and the Borel–Cantelli lemma, without the Erdős–Turán–Koksma inequality. It needs a larger $d$
  than the condition $d>2k/(k-\Delta)$ of the paper, where $\Delta$ is the dimension of the boundary.
  This does not affect the theorem.
- **Markers.** In Lemma A.2 the paper takes accumulation points of sequences of marker sets. We use the
  pigeonhole principle at each scale.
- **Scales.** The regions of the cover use scales with ratio 24 instead of 12, for the reason given
  below.
- **Rounding.** On the boundary of a region the paper uses an Euler cycle. We round real weights on a
  connected finite graph, by a rule that depends measurably on the weights. The bound for the change of
  the flow is $6\cdot3^d+1$, and it is $3^d$ in the paper.
- **Cells.** The paper uses the rectangular tilings of Gao and Jackson. We use cells around markers,
  with ties and distant points decided by a lexicographic order. The boundary of each cell lies in the
  union of at most $2\cdot5^d$ boundaries of cubes, two for each nearby marker, and this gives the bound
  directly.
- **Not formalized.** Section 7 of the paper, on the Borel complexity of the pieces.

### Two points in the text of the paper

They concern single lines of the text. The theorem and the plan of its proof are not affected. Both are
in arXiv version 2 (pp. 14–15 and 18–19) and in the published version (pp. 598 and 602–603).

- **The scales in the proof of Theorem 5.5.** With $r_i=n\cdot12^{i+1}$, the text bounds the diameter of a
  region by $r_i/2+6r_{i-1}+\dots+6r_0$ and says that this is at most $r_i$. For $i=2$ the sum is $1800n$ and
  $r_2=1728n$. With ratio 24 the inequality holds for every $i$, and the rest of the argument is the same.
  Also, part (2) of Lemma A.5 needs the sets in $Y$ to be connected. The hypothesis is not written there,
  and it holds where the lemma is used.
- **Remark 6.2**, which sketches a second proof with Voronoi cells. For two centres at distance
  more than $n$ and at most $2n$, it says that the points at the same distance, at most $n$, from both
  are $O(n^{d-1})$. In the supremum norm this can fail. For $d=2$ and centres $(0,0)$ and $(n+2,0)$,
  with $n\ge2$ even, there are $n^2/2+n+1$ such points. We say nothing about the size of the boundaries
  of the cells of the remark. The proof in Section 6 of the paper does not use it, and ours does not
  either.

## Related Lean results

We read the statements and the descriptions of these files. We did not compile them, and used no code
from them.

- [borel-equidecomposition](https://github.com/VictorLiwentao/borel-equidecomposition/blob/14eb4aae76d837de3a92252c6b0d444dac643bcc/Challenge.lean),
  by VictorLiwentao. In dimension $d\ge3$, two bounded Borel sets with nonempty interiors and equal volume
  are equidecomposable with finitely many Borel pieces and orientation-preserving rigid motions. It has
  no condition on the boundaries. It does not cover the line and the plane, and the motions include
  rotations. Here all $k\ge1$ are covered and only translations are used, with a condition on the
  boundaries.
- [BaireToast](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/SetTheory/Descriptive/BaireToast.lean),
  in formal-papers. A Borel graph of bounded degree on a Polish space has a Borel toast, that is, a
  family of finite regions with separated boundaries, outside an invariant meagre Borel set. The cover
  of step 4 reaches every point, but it is only for free actions of $\mathbb Z^d$, $d\ge2$, with maximal
  Borel marker sets, and it does not ask that two points of the same orbit lie in a common region.
- [LayeredBorelToast](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/SetTheory/Descriptive/LayeredBorelToast.lean),
  in formal-papers. From a sequence of Borel equivalence relations with bounded classes, it proves
  hyperfiniteness outside the orbits of the points that stay near the boundaries.
- [MarkerRegions](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/SetTheory/Descriptive/MarkerRegions.lean),
  in formal-papers. The rectangular marker regions of Gao and Jackson, for the free part of the shift of
  $\mathbb Z^n$ on two symbols.
- [borel-hyperfiniteness](https://github.com/shalunov/math/tree/d2e6106fe66166ba824189baffee7ca60d814885/borel-hyperfiniteness),
  in `shalunov/math`. Hyperfiniteness of the Borel actions of certain extensions of nilpotent groups.
  Its README does not mention flows or equidecompositions.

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
