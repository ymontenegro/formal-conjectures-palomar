# Three clouds cover the plane if and only if the continuum hypothesis holds

A *cloud* around a point $a$ of the plane is a set that every line through $a$
meets in finitely many points. Komjáth proved in 2001 that the continuum
hypothesis holds if and only if three clouds cover the plane. Together with
[Schmerl's converse](https://doi.org/10.4064/fm177-3-2) for larger $n$, this
measures the size of the continuum by the number of clouds needed.

[The statements](Challenge.lean) are the following.

- `komjath_schmerl`, the main theorem: for $n\ge1$ it is equivalent that
  $2^{\aleph_0}\le\aleph_n$, that $n+2$ clouds cover the plane, and that clouds
  around any $n+2$ distinct points, not all on one line, cover the plane.
- `komjath`: the continuum hypothesis holds if and only if three clouds cover
  the plane.
- `komjath_schmerl_general`: the main theorem in every real normed space of
  finite dimension at least 2.
- `iUnion_ne_univ_of_collinear`: finitely many clouds with collinear centers
  never cover the space.
- `two_clouds_ne_univ`: two clouds never cover the space.

## Proof outline

**From the continuum to clouds.** Take $n+2$ distinct noncollinear centers.

1. A point $x$ outside the lines through two centers lies on $n+2$ distinct
   lines through a center. Any two of them determine $x$.
2. If there are at most $\aleph_n$ lines, one can choose one of these lines for
   each $x$ so that no line is chosen infinitely often. This is an
   [induction on $n$](CloudsContinuum/Choice.lean). Well-order the lines so that
   initial segments have at most $\aleph_{n-1}$ elements, and close each segment
   under adding all the lines of $x$ when it has two of them. In the layer where
   this first happens, $x$ has at least $n+1$ lines, and the layers are disjoint.
   This is the induction in Komjáth's paper.
3. The cloud around $a$ contains the points whose chosen line passes through $a$.
   A line through two centers misses some other center and is added
   [to its cloud](CloudsContinuum/Cover.lean).

**From clouds to the continuum.** Suppose that $2^{\aleph_0}>\aleph_n$.

1. A product of sets of sizes $\aleph_0,\dots,\aleph_{n+1}$ is not covered by
   $n+2$ sets of which the $i$-th is finite on each line parallel to the axis $i$.
   This is [one half of a theorem of Kuratowski](CloudsContinuum/Kuratowski.lean).
2. Move the centers $a_i$ away from the origin. For small $t_i>0$ the map
   $t\mapsto(\sum t_ia_i)/(1+\sum t_i)$ is injective on each line parallel to the
   axis $i$ and sends it [into a line through $a_i$](CloudsContinuum/Converse.lean).
   This is the projective map of Schmerl in coordinates.
3. The preimages of $n+2$ clouds that cover the plane would contradict step 1.

[Main](CloudsContinuum/Main.lean) combines both directions, and
[Sharpness](CloudsContinuum/Sharpness.lean) has the two negative results.

## Sources

The mathematics is known, and we claim no priority. The contribution is the
formalization.

- P. Komjáth, *Three clouds may cover the plane*, Ann. Pure Appl. Logic 109
  (2001), 71–75, read in the [author's version](https://kope.web.elte.hu/html/pprs.html).
  The definition of a cloud, the direction to clouds for every $n$ (Theorems 1
  and 1′) and the converse for $n=1$ (Theorem 2). The proof of the first
  direction here follows its induction, with lines in place of half-lines.
- J. H. Schmerl, *How many clouds cover the plane?*, Fund. Math. 177 (2003),
  209–211. The converse for every $n$.
- S. Desrochers, [*Clouds in Higher Dimensions*](https://arxiv.org/abs/1910.06406).
  The statement with three conditions and its extension to $\mathbb R^N$.
- D. T. Soukup and L. Soukup, [*Infinite combinatorics plain and
  simple*](https://arxiv.org/abs/1705.06195), Section 6. A proof of the direction to
  clouds after Komjáth, and the remark that one or two clouds do not cover.
- A. Andretta and L. Notaro, [*The breadth of constructibility degrees and
  definable Sierpiński's coverings*](https://arxiv.org/abs/2408.10182), Section 5.1.
  The remark that collinear centers never suffice.
- C. Kuratowski, *Sur une caractérisation des alephs*, Fund. Math. 38 (1951),
  14–17, cited through Schmerl.

The other half of Kuratowski's theorem has a related Lean proof, in an indexed
form, in [PALOMAR-2026-12-08-000007](https://github.com/liuhua3251/erdos-623-erdos-hajnal).
The [metadata](formalization.yaml) records the scope and the checks.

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
