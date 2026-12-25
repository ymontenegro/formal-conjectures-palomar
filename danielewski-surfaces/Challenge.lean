/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Danielewski surfaces and the cancellation problem

W. Danielewski (1989, unpublished) showed that the complex surfaces `x y = z² - 1` and
`x² y = z² - 1` are not isomorphic although their products with a line are. K.-H. Fieseler
(1994) distinguished the surfaces for all pairs of exponents. L. Makar-Limanov (2001) studied the
locally nilpotent derivations of the surfaces `xⁿ y = P(z)`.

Surfaces are represented by their coordinate rings, which are quotients of `ℂ[x, y, z]`. The
product of a surface with a line corresponds to the ring of polynomials in one variable over the
coordinate ring. Isomorphisms are isomorphisms of `ℂ`-algebras.
-/

@[expose] public section

open Polynomial

namespace DanielewskiSurfaces

/-- The coordinate ring over `ℂ` of the surface `xⁿ y = P(z)`. The variables `x`, `y`, `z` are
`X 0`, `X 1`, `X 2`. -/
abbrev Coord (P : ℂ[X]) (n : ℕ) : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ Ideal.span
    {(MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - aeval (MvPolynomial.X 2) P :
      MvPolynomial (Fin 3) ℂ)}

/-- The coordinate ring over `ℂ` of the surface `xⁿ y = z² - 1`. -/
abbrev ClassicalCoord (n : ℕ) : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ Ideal.span
    {(MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - (MvPolynomial.X 2 ^ 2 - 1) :
      MvPolynomial (Fin 3) ℂ)}

/-- A derivation is locally nilpotent if each element is killed by some iterate. -/
def LocallyNilpotent {A : Type*} [CommRing A] [Algebra ℂ A] (E : Derivation ℂ A A) : Prop :=
  ∀ a, ∃ k : ℕ, E^[k] a = 0

/-- The Makar-Limanov invariant: the intersection of the kernels of all locally nilpotent
derivations. -/
def makarLimanov (A : Type*) [CommRing A] [Algebra ℂ A] : Subalgebra ℂ A where
  carrier := {a | ∀ E : Derivation ℂ A A, LocallyNilpotent E → E a = 0}
  mul_mem' := fun ha hb E hE => by rw [E.leibniz, ha E hE, hb E hE, smul_zero, smul_zero, add_zero]
  add_mem' := fun ha hb E hE => by rw [map_add, ha E hE, hb E hE, add_zero]
  algebraMap_mem' := fun r E _ => E.map_algebraMap r

/-- If `P` has simple roots, the cylinders over the surfaces `xⁿ y = P(z)` with `n ≥ 1` are all
isomorphic. -/
theorem cylinders (P : ℂ[X]) (hsep : P.Separable) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nonempty ((Coord P n)[X] ≃ₐ[ℂ] (Coord P m)[X]) := by
  sorry

/-- The exponent is an invariant of the surface, also for two different polynomials: if
`xⁿ y = P(z)` and `xᵐ y = Q(z)` are isomorphic, then `n = m`. -/
theorem exponent_eq (P Q : ℂ[X]) (hP : 2 ≤ P.natDegree) (hPsep : P.Separable)
    (hQ : 2 ≤ Q.natDegree) (hQsep : Q.Separable) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : Nonempty (Coord P n ≃ₐ[ℂ] Coord Q m)) : n = m := by
  sorry

/-- **Main theorem.** Let `P` be a complex polynomial of degree at least `2` with simple roots, and
let `n ≠ m` be positive. The cylinders over the surfaces `xⁿ y = P(z)` and `xᵐ y = P(z)` are
isomorphic, and the surfaces are not. -/
theorem danielewski_surfaces (P : ℂ[X]) (hdeg : 2 ≤ P.natDegree) (hsep : P.Separable) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) :
    Nonempty ((Coord P n)[X] ≃ₐ[ℂ] (Coord P m)[X]) ∧ IsEmpty (Coord P n ≃ₐ[ℂ] Coord P m) := by
  sorry

/-- **Danielewski (1989).** The cylinders over the surfaces `x y = z² - 1` and `x² y = z² - 1` are
isomorphic, and the surfaces are not. -/
theorem danielewski :
    Nonempty ((ClassicalCoord 1)[X] ≃ₐ[ℂ] (ClassicalCoord 2)[X]) ∧
      IsEmpty (ClassicalCoord 1 ≃ₐ[ℂ] ClassicalCoord 2) := by
  sorry

/-- For `n ≥ 2` the Makar-Limanov invariant of `xⁿ y = P(z)` is `ℂ[x]`. -/
theorem makarLimanov_coord (P : ℂ[X]) (hdeg : 2 ≤ P.natDegree) {n : ℕ} (hn : 2 ≤ n) :
    makarLimanov (Coord P n) =
      Algebra.adjoin ℂ {(Ideal.Quotient.mk _ (MvPolynomial.X 0) : Coord P n)} := by
  sorry

/-- The Makar-Limanov invariant of `x y = P(z)` is `ℂ`. -/
theorem makarLimanov_coord_one (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) :
    makarLimanov (Coord P 1) = ⊥ := by
  sorry

end DanielewskiSurfaces
