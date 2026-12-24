/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import PeakNesting.Bijection

/-!
# Failure of ultra log-concavity for the polynomials defined through graphs

Transfers the two numerical failures of `PeakNesting.Paths` along `Pnest_eq` and `PnestC_eq`.
-/

@[expose] public section

open Polynomial

namespace UIG.Refutation

lemma ulc_map {p : ℕ[X]} (h : CoeffsULC p) :
    PnestULC.UltraLogConcave (p.map (Nat.castRingHom ℚ)) := by
  intro i h1 h2
  rw [natDegree_map_eq_of_injective (RingHom.injective_nat _)] at h2 ⊢
  have h3 := h i h1 (by omega)
  beta_reduce at h3
  simp only [coeff_map, eq_natCast]
  rw [mul_comm, ← Rat.cast_le (K := ℝ)]
  push_cast
  exact h3

theorem not_ulc_Pnest_130 : ¬ CoeffsULC (Pnest 130) := fun h =>
  PnestULC.not_ulc_pnest_130 (by have := ulc_map h; rwa [Pnest_eq 129] at this)

theorem not_ulc_PnestC_139 : ¬ CoeffsULC (PnestC 139) := fun h =>
  PnestULC.not_ulc_pnestc_139 (by have := ulc_map h; rwa [PnestC_eq 138] at this)

end UIG.Refutation
