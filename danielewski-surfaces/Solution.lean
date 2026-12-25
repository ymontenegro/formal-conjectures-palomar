/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Classical

/-!
# Danielewski surfaces and the cancellation problem

W. Danielewski (1989, unpublished) showed that the complex surfaces `x y = z² - 1` and
`x² y = z² - 1` are not isomorphic although their products with a line are. K.-H. Fieseler
(1994) distinguished the surfaces for all pairs of exponents. L. Makar-Limanov (2001) studied the
locally nilpotent derivations of the surfaces `xⁿ y = P(z)`.

The proofs are in the library `DanielewskiSurfaces`.
-/

public section

open Polynomial

namespace DanielewskiSurfaces

/-- If `P` has simple roots, the cylinders over the surfaces `xⁿ y = P(z)` with `n ≥ 1` are all
isomorphic. -/
theorem cylinders (P : ℂ[X]) (hsep : P.Separable) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nonempty ((Coord P n)[X] ≃ₐ[ℂ] (Coord P m)[X]) :=
  cylinders_proof hsep hn hm

/-- The exponent is an invariant of the surface, also for two different polynomials: if
`xⁿ y = P(z)` and `xᵐ y = Q(z)` are isomorphic, then `n = m`. -/
theorem exponent_eq (P Q : ℂ[X]) (hP : 2 ≤ P.natDegree) (hPsep : P.Separable)
    (hQ : 2 ≤ Q.natDegree) (hQsep : Q.Separable) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : Nonempty (Coord P n ≃ₐ[ℂ] Coord Q m)) : n = m :=
  h.elim fun e => exponent_unique hP hPsep hQ hQsep hn hm e

/-- **Main theorem.** Let `P` be a complex polynomial of degree at least `2` with simple roots, and
let `n ≠ m` be positive. The cylinders over the surfaces `xⁿ y = P(z)` and `xᵐ y = P(z)` are
isomorphic, and the surfaces are not. -/
theorem danielewski_surfaces (P : ℂ[X]) (hdeg : 2 ≤ P.natDegree) (hsep : P.Separable) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) :
    Nonempty ((Coord P n)[X] ≃ₐ[ℂ] (Coord P m)[X]) ∧ IsEmpty (Coord P n ≃ₐ[ℂ] Coord P m) :=
  ⟨cylinders P hsep hn hm, ⟨fun e => hnm (exponent_eq P P hdeg hsep hdeg hsep hn hm ⟨e⟩)⟩⟩

/-- **Danielewski (1989).** The cylinders over the surfaces `x y = z² - 1` and `x² y = z² - 1` are
isomorphic, and the surfaces are not. -/
theorem danielewski :
    Nonempty ((ClassicalCoord 1)[X] ≃ₐ[ℂ] (ClassicalCoord 2)[X]) ∧
      IsEmpty (ClassicalCoord 1 ≃ₐ[ℂ] ClassicalCoord 2) :=
  classical (by decide) le_rfl one_le_two

/-- For `n ≥ 2` the Makar-Limanov invariant of `xⁿ y = P(z)` is `ℂ[x]`. -/
theorem makarLimanov_coord (P : ℂ[X]) (hdeg : 2 ≤ P.natDegree) {n : ℕ} (hn : 2 ≤ n) :
    makarLimanov (Coord P n) =
      Algebra.adjoin ℂ {(Ideal.Quotient.mk _ (MvPolynomial.X 0) : Coord P n)} :=
  makarLimanov_eq hdeg hn

/-- The Makar-Limanov invariant of `x y = P(z)` is `ℂ`. -/
theorem makarLimanov_coord_one (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) :
    makarLimanov (Coord P 1) = ⊥ :=
  makarLimanov_one_eq (by omega)

end DanielewskiSurfaces
