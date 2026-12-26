# The Conway–Sloane tetralattice pairs

For positive real numbers $a_0,a_1,a_2,a_3$, Conway and Sloane defined two lattices $L_\pm$ in
$\mathbb R^4$, spanned by the columns of
$$\frac{1}{\sqrt{12}}\operatorname{diag}(\sqrt{a_0},\sqrt{a_1},\sqrt{a_2},\sqrt{a_3})\,T_\pm,\qquad
T_\pm=\begin{pmatrix}\pm3&1&1&1\\-1&\pm3&-1&1\\-1&1&\pm3&-1\\-1&-1&1&\pm3\end{pmatrix}.$$
They proved that $L_+$ and $L_-$ have the same number of vectors of each length, and conjectured
that the lattices are not isometric when $a_0<a_1<a_2<a_3$. Cerviño and Hein proved the conjecture
in 2011. This project proves in Lean the complete statement for all positive parameters.

[The statements](Challenge.lean) are written with Mathlib notions and five short definitions. The
main theorem uses only `T` and `L`; `gram`, `S₁` and `S₂` serve the statements on Gram matrices and
on the forms of Schiemann.

- `conway_sloane`, the main theorem. There is a bijection $L_+\to L_-$ that preserves the norm,
  and for each $r$ the vectors of norm $r$ form finite sets of the same size. Moreover $L_+$ and
  $L_-$ are isometric as metric spaces if and only if two parameters coincide, and the same holds
  for linear isometries of $\mathbb R^4$ mapping $L_+$ onto $L_-$.
- `isZLattice`: $L_\pm$ are discrete subgroups that span $\mathbb R^4$.
- `exists_equiv_abs`: the bijection preserves the absolute value of every coordinate.
- `cervino_hein`: the Gram matrices $T_\pm^{\mathsf T}\operatorname{diag}(a)T_\pm$ are not equivalent
  over $\mathbb Z$ if and only if the parameters are pairwise distinct.
- `quotient_isometric_iff` and `flat_tori_isometric_iff`: two quotients $V/\Lambda_1$ and
  $V/\Lambda_2$ by discrete subgroups, with the quotient distance, are isometric if and only if a
  linear isometry maps $\Lambda_1$ onto $\Lambda_2$. Hence the flat tori $\mathbb R^4/L_\pm$ are
  isometric as metric spaces exactly when two parameters coincide.
- `schiemann_same_representations` and `schiemann_not_equivalent`: the quaternary forms $S_1$ and
  $S_2$ of Schiemann represent every integer equally often and are not equivalent over
  $\mathbb Z$. For $a=(1,7,13,19)$ and suitable $V_1,V_2\in GL_4(\mathbb Z)$, we have
  $12S_1=V_1^{\mathsf T}G_-V_1$ and $12S_2=V_2^{\mathsf T}G_+V_2$, where
  $G_\pm=T_\pm^{\mathsf T}\operatorname{diag}(a)T_\pm$ is the matrix `gram`, without the factor
  $1/12$. Thus $S_1$ and $S_2$ are Gram matrices of $L_-$ and $L_+$ in other bases than the
  generators displayed above.

Equal lengths are stated as equal numbers of lattice vectors of each norm, that is, equal theta
series. The statements on tori concern metric spaces; nothing is claimed about the Laplace
spectrum.

## Proof outline

1. **Integer coordinates** ([Coordinates](ConwaySloane/Coordinates.lean)). Since
   $T_\pm T_\pm^{\mathsf T}=12$, the lattice $T_\pm\mathbb Z^4$ is described by congruences modulo 2,
   4 and 3. The condition modulo 3 is the same for both signs. From here on, a vector of $L_\pm$ is
   represented by $v\in T_\pm\mathbb Z^4$, and we use the form $B(v,w)=\sum_i a_iv_iw_i$, which is
   12 times the Euclidean inner product of the corresponding vectors of $L_\pm$.
2. **Equal lengths** ([Main](ConwaySloane/Main.lean)). The map $\Psi$ of Conway and Sloane changes
   the sign of the first coordinate divisible by 3. It sends $L_+$ onto $L_-$.
3. **Invariant** ([Invariant](ConwaySloane/Invariant.lean)). For each $t$, the sum of
   $B(l,k)^2$ over the pairs $l,k\in T_\pm\mathbb Z^4$ with $B(l,l)+B(k,k)=t$ is finite and
   invariant under isometries of $L_\pm$. Cerviño and Hein use the corresponding series $\Theta_{1,1}$.
4. **Cancellation** ([Sorted](ConwaySloane/Sorted.lean)). Let $K=T_+\mathbb Z^4\cap3\mathbb Z^4$ be
   the set of vectors of $T_+\mathbb Z^4$ with all coordinates divisible by 3. A vector of
   $T_+\mathbb Z^4$ outside $K$ has exactly one coordinate divisible by 3, and its position is the
   class of the vector; $K$ is one more class. Through $\Psi$, the difference of the two sums is the
   sum of $B(l,k)^2-B(\Psi l,\Psi k)^2$ over the pairs in $T_+\mathbb Z^4$. An involution cancels the
   pairs with exactly one vector in $K$, and pairs in the same class contribute zero, as in
   Lemma 3.6 and Corollary 3.7 of Cerviño and Hein.
5. **First term** ([MinimalPairs](ConwaySloane/MinimalPairs.lean)). If $a_0<a_1<a_2<a_3$, the first
   $t$ with a contribution left is $\min(10a_0+10a_1+2a_2+2a_3,\ 25a_0+5a_1+5a_2+a_3)$. There each
   remaining pair, of two different classes other than $K$, contributes $-12(a_1-a_0)(a_3-a_2)$ or
   $-96a_0(a_2-a_1)$. The squares of the coordinates of each vector of $T_+\mathbb Z^4$ outside $K$
   dominate one of a few patterns, so the comparison reduces to linear inequalities.
6. **Any order** ([Permutations](ConwaySloane/Permutations.lean)). A transposition of two
   parameters, with suitable signs, exchanges $L_+$ and $L_-$, as in Remark (ii) of Conway and
   Sloane. The separation by the invariant is symmetric in the two lattices, so the general case
   reduces to the ordered one.
7. **Converse** ([Converse](ConwaySloane/Converse.lean)). If two parameters coincide, the
   corresponding signed transposition is an isometry of $\mathbb R^4$ mapping $L_+$ onto $L_-$,
   and an integral equivalence of the Gram matrices.
8. **Intrinsic isometries** ([Main](ConwaySloane/Main.lean)). An isometry $L_+\to L_-$ of metric
   spaces, normalized to fix $0$, preserves inner products, so it already preserves the invariant.
9. **Tori** ([FlatTori](ConwaySloane/FlatTori.lean)). An isometry of tori is a linear isometry
   near each point. Its linear part is locally constant, hence constant, and maps one lattice onto
   the other.

## Sources

The mathematics is known, and we claim no priority. Conway and Sloane
([IMRN 1992](http://neilsloane.com/doc/nipp.pdf), authors' copy) proved the equality of lengths,
observed the symmetries of the parameters and the case of two equal parameters, and stated the
conjecture.
[Cerviño and Hein](https://arxiv.org/abs/0910.2127) proved non-isometry for
$0<a_0<a_1<a_2<a_3$; our proof follows their strategy. The complete equivalence for all positive
parameters is Theorem 4.2 of [Nilsson, Rowlett and Rydell](https://arxiv.org/abs/2110.09457), who
attribute it to these two papers. The pair of Schiemann (1990) is cited through them. The
[metadata](formalization.yaml) records which sources we read and which we cite through others.

Earlier Lean work on related questions:
[theaetetus](https://github.com/typhdotcom/theaetetus/blob/b5bb537423cfe2f0f9793c9ec3344d157a992752/Theaetetus/CosetSeparation.lean)
proves that the two forms of Schiemann are not equivalent, without their equal theta series;
[TauCeti](https://github.com/TauCetiProject/TauCeti/blob/a95df791fb4503b05fe4d06415952ec2dc2634cf/TauCeti/NumberTheory/ModularForms/ThetaSeries/RankSixteen.lean)
proves that $E_8\oplus E_8$ and $D_{16}^+$ have the same theta series and are not isometric; and
[PaperLib](https://github.com/google-deepmind/formal-papers/blob/25addd1f9048aa96a5b27e538f332004ce1564c8/PaperLib/Geometry/Riemannian/LatticeFlatTorus/Isometry.lean)
classifies flat tori up to Riemannian isometry. We did not use their code. We found no earlier
formalization of this family; the search is described in the metadata.

## Local checks

From this directory, with the pinned Lean toolchain and Bubblewrap on Linux, run the following
commands.

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The placeholders in `Challenge.lean` mark the statements to compare.
The solution uses only `propext`, `Classical.choice` and `Quot.sound`.
The [repository license](../LICENSE) is Apache-2.0.

The project is AI-assisted, as recorded in the metadata.
