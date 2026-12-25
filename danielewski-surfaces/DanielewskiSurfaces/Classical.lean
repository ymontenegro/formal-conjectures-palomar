/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Cylinders
public import DanielewskiSurfaces.Exponents

/-!
# The surfaces `xⁿ y = z² - 1`
-/

public section

open Polynomial

namespace DanielewskiSurfaces

/-- The ring `ClassicalCoord n` is `Coord P n` for `P = z² - 1`. -/
noncomputable def classicalEquiv (n : ℕ) :
    ClassicalCoord n ≃ₐ[ℂ] Coord (X ^ 2 - 1) n :=
  Ideal.quotientEquivAlgOfEq ℂ (by simp)

theorem separable_quadratic : (X ^ 2 - 1 : ℂ[X]).Separable := by
  simpa using separable_X_pow_sub_C (1 : ℂ) (n := 2) (by norm_num) one_ne_zero

theorem natDegree_quadratic : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
  simpa using natDegree_X_pow_sub_C (n := 2) (a := (1 : ℂ))

/-- The case `P = z² - 1`, for all pairs of different positive exponents. -/
theorem classical {n m : ℕ} (hnm : n ≠ m) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nonempty ((ClassicalCoord n)[X] ≃ₐ[ℂ] (ClassicalCoord m)[X]) ∧
      IsEmpty (ClassicalCoord n ≃ₐ[ℂ] ClassicalCoord m) := by
  constructor
  · obtain ⟨e⟩ := cylinders_proof separable_quadratic hn hm
    exact ⟨((Polynomial.mapAlgEquiv (classicalEquiv n)).trans e).trans
      (Polynomial.mapAlgEquiv (classicalEquiv m)).symm⟩
  · refine ⟨fun φ => hnm ?_⟩
    have h2 := natDegree_quadratic.ge
    exact exponent_unique h2 separable_quadratic h2 separable_quadratic hn hm
      (((classicalEquiv n).symm.trans φ).trans (classicalEquiv m))

end DanielewskiSurfaces
