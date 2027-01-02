# The unitaries of Voiculescu

Let $\omega=e^{2\pi i/n}$, let $S$ be the cyclic shift of $\mathbb C^n$, and let
$\Omega=\mathrm{diag}(1,\omega,\dots,\omega^{n-1})$. These unitary matrices almost
commute when $n$ is large, because $\|S\Omega-\Omega S\|=2\sin(\pi/n)$ in the
operator norm. Voiculescu proved in 1983 that they nevertheless stay away from all
pairs of commuting unitaries. This project proves in Lean that, for $n\ge2$,
$$\min\{\|U-S\|+\|V-\Omega\| : U,V\text{ unitary},\ UV=VU\}=2\cos\frac{\pi}{2n}.$$

[The statements](Challenge.lean) are the following.

- `isLeast_distance`, the main theorem: the minimum above, for $n\ge2$. It is
  attained at $U=V=S$.
- `norm_commutator`: $\|S\Omega-\Omega S\|=2\sin(\pi/n)$.
- `two_cos_le_source`: the same lower bound for the matrix
  $\mathrm{diag}(\omega,\omega^2,\dots,\omega^n)$ of Hastings and Loring.
- `not_uniformly_close_to_commuting`: for pairs of unitaries, no $\delta(\varepsilon)$
  works in all dimensions. The analogue of Lin's theorem fails.

## Proof outline

1. **Relation.** Let $U$ and $V$ be commuting unitaries. Put $X=SU^*$, $Y=\Omega V^*$,
   $X'=VXV^*$ and $Y'=UYU^*$. The relation $\Omega S=\omega S\Omega$ gives
   $YX'=\omega XY'$. See [Basic](VoiculescuUnitaries/Basic.lean) and
   [ArcBound](VoiculescuUnitaries/ArcBound.lean).
2. **Arcs.** The matrix $X$ turns each vector by an angle of at most
   $\alpha=2\arcsin(\|U-S\|/2)$, and $Y$ by at most
   $\beta=2\arcsin(\|V-\Omega\|/2)$. Angles add under products, by the triangle
   inequality, and do not grow along the segment to the identity. If a matrix
   turns every vector by at most some angle less than $\pi$, all the matrices of this
   segment are invertible.
3. **Two homotopies.** Suppose that $\alpha+\beta<\pi-\pi/n$, and consider the loop
   $$t\mapsto\frac{\det((1-t)+tYX')}{\det((1-t)+tXY')}.$$
   Contracting $X$ and $Y$ to the identity shows that its winding number is 0. For
   the second homotopy, replace $YX'$ in the numerator by $M_s=e^{2\pi is/n}XY'$
   for $0\le s\le1$. Since unitary conjugation preserves angles, both $M_0=XY'$
   and $M_1=YX'$ turn each nonzero vector by at most $\alpha+\beta$. Measure the
   rotation from the nearer endpoint, $M_0$ for $s\le1/2$ and $M_1$ for $s\ge1/2$.
   The extra rotation has magnitude $(2\pi/n)\min(s,1-s)\le\pi/n$. The triangle
   inequality therefore bounds the angle for $M_s$ by $\alpha+\beta+\pi/n$,
   which is strictly less than $\pi$ by hypothesis. By Step 2, the segments from
   $I$ to $M_s$ and from $I$ to $M_0$ consist of invertible matrices. Thus both
   determinants are nonzero for all $s,t\in[0,1]$.

   The quotient starts at $1$ and ends at $\det(e^{2\pi is/n}I)=e^{2\pi is}$.
   Multiplying by $e^{-2\pi ist}$ closes each path in $\mathbb C\setminus\{0\}$.
   At $s=0$ the loop is constant. By homotopy invariance, all these
   loops have winding number 0. For $s=1$ the factor is $e^{-2\pi it}$, and removing
   it adds one turn. Hence the original loop has winding number 1. This is a
   contradiction, so $\alpha+\beta\ge\pi-\pi/n$, and the lower bound follows. The
   invariance of the winding number is in
   [Winding](VoiculescuUnitaries/Winding.lean).
4. **Equality.** The matrix $S^*\Omega$ is unitary and its $n$-th power is a scalar.
   This restricts its eigenvalues and gives $\|S-\Omega\|\le2\cos(\pi/(2n))$. See
   [Distance](VoiculescuUnitaries/Distance.lean).

## Sources

The mathematics is known, and we claim no priority for it.

- The example and the qualitative theorem are due to
  [Voiculescu](https://acta.bibl.u-szeged.hu/14910/1/math_045_429-431.pdf) (1983),
  who used spectral projections.
- [Exel and Loring](https://doi.org/10.1090/S0002-9939-1989-0975641-9) (1989) gave
  an elementary proof with winding numbers of determinants, for all commuting
  matrices and $n\ge7$.
- [Hastings and Loring](https://doi.org/10.1063/1.3274817) (2010) gave the bound
  $2(1-\sin(\pi/n))$ for the sum. We read their Section 4 in
  [arXiv:0910.5490](https://arxiv.org/abs/0910.5490).
- [Loring](https://doi.org/10.3842/SIGMA.2014.077) (2014, Theorem 2.3) proved a
  bound for general pairs of unitaries that gives $2\cos(\pi/(2n))$ here, for
  $n\ge3$. We did not find in his Section 2 that it is attained.
- The exact value, with equality and $n=2$, is in the Hexagon preprint
  [hexagon:2612.01180v1](https://hexagonmath.org/2612.01180v1) of December 2026,
  contributed by Floris Alderliefste. It declares that its text is primarily
  AI-generated and that no human has checked it. Step 1 above is close to its
  Proposition 3.2, which then compares traces of logarithms instead of using
  homotopies.

The contribution of this project is the formalization. The
[metadata](formalization.yaml) records which sources were read and which are cited
through others.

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
