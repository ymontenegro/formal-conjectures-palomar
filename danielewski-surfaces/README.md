# Danielewski surfaces and the cancellation problem

If the products of two complex surfaces with a line are isomorphic, the surfaces
need not be isomorphic. Danielewski found the first example in 1989: the surfaces
$xy=z^2-1$ and $x^2y=z^2-1$. This project proves it in Lean for the surfaces
$x^ny=P(z)$, where $P$ is a complex polynomial of degree at least 2 with simple
roots.

Surfaces are represented by their coordinate rings
$A_n=\mathbb C[x,y,z]/(x^ny-P(z))$, and isomorphisms are isomorphisms of
$\mathbb C$-algebras. [The statements](Challenge.lean) are the following.

- `danielewski_surfaces`, the main theorem: if $n\ne m$ are positive, then
  $A_n[t]\cong A_m[t]$ and $A_n\not\cong A_m$.
- `danielewski`: the original example, $P=z^2-1$ with exponents 1 and 2.
- `cylinders`: $A_n[t]\cong A_m[t]$ for all $n,m\ge1$.
- `exponent_eq`: if $x^ny=P(z)$ and $x^my=Q(z)$ are isomorphic, then $n=m$. The
  polynomials $P$ and $Q$ may differ.
- `makarLimanov_coord` and `makarLimanov_coord_one`: the intersection of the
  kernels of all locally nilpotent derivations of $A_n$ is $\mathbb C[x]$ for
  $n\ge2$, and $\mathbb C$ for $n=1$.

## Proof outline

**Cylinders.** Choose a polynomial $v$ with $vP'\equiv1$ modulo $P$. Let $S$ and
$T$ be the variables added to $A_n$ and $A_{n+1}$. The isomorphism is given by
$$z_1=z_2+x^nT,\qquad y_1=\frac{P(z_1)}{x^n},\qquad S=\frac{v(z_1)y_1-T}{x}.$$
Both quotients are polynomials in $x,y_2,z_2,T$. The inverse uses
$T=v(z_1)y_1-xS$. For exponents 1 and 2 this is the isomorphism in Section 5.1 of
[Moser-Jauslin and Poloni](https://doi.org/10.1007/s13366-020-00548-x), who
attribute the case $z^2-1$ to Russell. See
[Cylinders](DanielewskiSurfaces/Cylinders.lean).

**Exponents.** The proof is an elementary variant of the method of
Makar-Limanov.

1. A locally nilpotent derivation $E$ of a domain defines a degree, which is
   additive on products and drops by one under $E$. Hence $a\mid E(a)$ implies
   $E(a)=0$. See [Degree](DanielewskiSurfaces/Degree.lean).
2. The equation is homogeneous for $\deg x=1$, $\deg z=0$, $\deg y=-n$. The lowest
   homogeneous part of $E$ is again locally nilpotent. See
   [Grading](DanielewskiSurfaces/Grading.lean).
3. If $n\ge2$, a homogeneous locally nilpotent derivation of degree at most 0 is
   zero. So $E$ raises degrees, $x$ divides $E(x)$, and $E(x)=0$. See
   [Vanishing](DanielewskiSurfaces/Vanishing.lean).
4. The derivation $x\mapsto0$, $y\mapsto P'(z)$, $z\mapsto x^n$ has kernel
   $\mathbb C[x]$. With the symmetry $x\leftrightarrow y$ of $A_1$ this gives the
   two invariants, and separates $n=1$ from $n\ge2$. See
   [Kernel](DanielewskiSurfaces/Kernel.lean) and
   [MakarLimanov](DanielewskiSurfaces/MakarLimanov.lean).
5. For $2\le m<n$, an isomorphism $A_m\cong A_n$ sends $x$ to a polynomial $p(x)$ of
   degree 1. Transport the derivation of step 4 from $A_m$ to $A_n$. Evaluation at
   two roots of the polynomial shows that $x^n$ divides $p(x)^m$, which is
   impossible. See [Exponents](DanielewskiSurfaces/Exponents.lean).

## Sources

The mathematics is known, and we claim no priority. The example is due to
Danielewski, in an unpublished preprint. Poloni
[attributes](https://doi.org/10.1007/s00031-011-9146-5) the case of all exponents
for $z(z-1)$ to Fieseler, and the classification of the surfaces $x^ny=P(z)$ to
Makar-Limanov for $n\ge2$ and Daigle for $n\ge1$. Remark 1.5 of
[Fieseler](https://doi.org/10.1007/BF02564471) gives the general reason why the
cylinders are isomorphic, and Lemma 2.10 of [Daigle](https://doi.org/10.18910/7758)
treats the case $n=1$. Explicit isomorphisms of the
cylinders, also for two polynomials of the same degree, are in
[Moser-Jauslin and Poloni](https://doi.org/10.1007/s13366-020-00548-x).

An earlier Lean file of Left to Solve,
[`mo-464499`](https://github.com/lefttosolve2/open-math-agents/blob/02ed0eed30e07b9aae60f311bdb2ac9935d85b08/proofs/mo-464499.lean),
proves the isomorphism of cylinders for $z(z-1)$ and exponents 1 and 2. It uses
the same isomorphism, but we did not use its code. The contribution of this project is the formalization. The
[metadata](formalization.yaml) records which sources we read and which we cite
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
