/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CloudsContinuum.Lines

/-!
# The hypotheses on the centers are needed

Finitely many clouds with collinear centers never cover the space. In particular, two clouds never
cover it.
-/

@[expose] public section

open Module

namespace Clouds.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finitely many clouds with collinear centers do not cover the space. -/
theorem iUnion_ne_univ_of_collinear [Nontrivial E] {ι : Type*} [Finite ι] (a : ι → E)
    (hcol : Collinear ℝ (Set.range a)) (C : ι → Set E) (hC : ∀ i, IsCloud (a i) (C i)) :
    ⋃ i, C i ≠ Set.univ := by
  intro hcov
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).1 hcol
  obtain ⟨w, hw, hv⟩ : ∃ w : E, w ≠ 0 ∧ ∀ q ∈ Set.range a, ∃ r : ℝ, q = r • w +ᵥ p := by
    by_cases h : v = 0
    · obtain ⟨u, hu⟩ := exists_ne (0 : E)
      refine ⟨u, hu, fun q hq => ⟨0, ?_⟩⟩
      obtain ⟨r, hr⟩ := hv q hq
      simpa [h] using hr
    · exact ⟨v, h, hv⟩
  have hmem : ∀ r : ℝ, r • w +ᵥ p ∈ AffineSubspace.mk' p (ℝ ∙ w) := fun r => by
    rw [AffineSubspace.mem_mk', vadd_vsub]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  have hfin : (AffineSubspace.mk' p (ℝ ∙ w) : Set E).Finite := by
    rw [← Set.inter_univ (AffineSubspace.mk' p (ℝ ∙ w) : Set E), ← hcov, Set.inter_iUnion]
    refine Set.finite_iUnion fun i => hC i _ ?_ ?_
    · obtain ⟨r, hr⟩ := hv (a i) (Set.mem_range_self i)
      rw [hr]
      exact hmem r
    · rw [AffineSubspace.direction_mk', finrank_span_singleton hw]
  refine Set.infinite_univ (α := ℝ) (Set.Finite.of_finite_image (f := fun r : ℝ => r • w +ᵥ p)
    (hfin.subset ?_) ?_)
  · rintro _ ⟨r, -, rfl⟩
    exact hmem r
  · intro r _ s _ h
    exact smul_left_injective ℝ hw (vadd_right_cancel p h)

/-- Two clouds never cover the space. -/
theorem two_clouds_ne_univ [Nontrivial E] (a : Fin 2 → E) (C : Fin 2 → Set E)
    (hC : ∀ i, IsCloud (a i) (C i)) : ⋃ i, C i ≠ Set.univ := by
  refine iUnion_ne_univ_of_collinear a ((collinear_pair ℝ (a 0) (a 1)).subset ?_) C hC
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp

end Clouds.Proofs
