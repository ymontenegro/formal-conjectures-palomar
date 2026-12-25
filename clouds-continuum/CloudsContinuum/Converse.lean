/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CloudsContinuum.Lines
public import CloudsContinuum.Kuratowski
public import Mathlib.Analysis.Real.Cardinality

/-!
# From clouds to the continuum (Schmerl)

If `n + 2` clouds cover an infinite real normed space, then `𝔠 ≤ ℵ_n`. The map `Phi` sends the lines
parallel to the axis `i` into lines through the center `a i`. The centers may be equal or
collinear.
-/

@[expose] public section

open Cardinal Set Module Function

namespace Clouds.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projective map in coordinates. -/
noncomputable def Phi (N : ℕ) (v : E) (b : ℕ → E) (p : ℕ → ℝ) : E :=
  v + (1 + ∑ j ∈ Finset.range N, p j)⁻¹ • ∑ j ∈ Finset.range N, p j • b j

lemma Phi_update (N : ℕ) (v : E) (b : ℕ → E) (p : ℕ → ℝ) {i : ℕ} (hi : i < N) (t : ℝ)
    (h : 1 + ∑ j ∈ (Finset.range N).erase i, p j + t ≠ 0) :
    Phi N v b (update p i t) = (v + b i) + (1 + ∑ j ∈ (Finset.range N).erase i, p j + t)⁻¹ •
      (∑ j ∈ (Finset.range N).erase i, p j • (b j - b i) - b i) := by
  have hi' := Finset.mem_range.2 hi
  have e1 : ∑ j ∈ Finset.range N, update p i t j =
      t + ∑ j ∈ (Finset.range N).erase i, p j := by
    rw [← Finset.add_sum_erase _ _ hi']
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  have e2 : ∑ j ∈ Finset.range N, update p i t j • b j =
      t • b i + ∑ j ∈ (Finset.range N).erase i, p j • b j := by
    rw [← Finset.add_sum_erase _ _ hi']
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [Phi, e1, e2]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  set s := ∑ j ∈ (Finset.range N).erase i, p j
  set u := ∑ j ∈ (Finset.range N).erase i, p j • b j
  rw [show 1 + (t + s) = 1 + s + t by ring]
  have h2 : t • b i + u = (1 + s + t) • b i + (u - s • b i - b i) := by module
  rw [h2, smul_add, inv_smul_smul₀ h]
  module

omit [NormedSpace ℝ E] in
lemma exists_eps (N : ℕ) (b : ℕ → E) (hb : ∀ i < N, b i ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ i < N, ε * ∑ j ∈ (Finset.range N).erase i, ‖b j - b i‖ < ‖b i‖ := by
  have h : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i ∈ Finset.range N,
      ε * ∑ j ∈ (Finset.range N).erase i, ‖b j - b i‖ < ‖b i‖ := by
    rw [Filter.eventually_all_finset]
    intro i hi
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    simpa using hb i (Finset.mem_range.1 hi)
  obtain ⟨ε, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, fun i hi => h1 i (Finset.mem_range.2 hi)⟩

/-- If the other coordinates lie in `(0, ε)`, the fiber in direction `i` is finite. -/
lemma finite_fiber {N : ℕ} {v : E} {b : ℕ → E} {ε : ℝ}
    (hε : ∀ i < N, ε * ∑ j ∈ (Finset.range N).erase i, ‖b j - b i‖ < ‖b i‖)
    {i : ℕ} (hi : i < N) {C : Set E} (hC : IsCloud (v + b i) C) {p : ℕ → ℝ}
    (hp : ∀ j < N, p j ∈ Ioo 0 ε) :
    {t ∈ Ioo 0 ε | Phi N v b (update p i t) ∈ C}.Finite := by
  set s := ∑ j ∈ (Finset.range N).erase i, p j with hs
  set w := ∑ j ∈ (Finset.range N).erase i, p j • (b j - b i) - b i with hw
  have hmem : ∀ j ∈ (Finset.range N).erase i, p j ∈ Ioo 0 ε :=
    fun j hj => hp j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j hj => (hmem j hj).1.le
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : ‖b i‖ ≤ ε * ∑ j ∈ (Finset.range N).erase i, ‖b j - b i‖ := by
      refine (congrArg norm (sub_eq_zero.1 h0)).symm.le.trans ?_
      rw [Finset.mul_sum]
      refine (norm_sum_le (E := E) _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hmem j hj).1.le]
      exact mul_le_mul_of_nonneg_right (hmem j hj).2.le (norm_nonneg (b j - b i))
    exact absurd (hε i hi) (not_lt.2 h1)
  have hPhi : ∀ t ∈ Ioo 0 ε, Phi N v b (update p i t) = (v + b i) + (1 + s + t)⁻¹ • w :=
    fun t ht => Phi_update N v b p hi t (by have := ht.1; positivity)
  refine Set.Finite.of_finite_image (f := fun t => Phi N v b (update p i t))
    ((hC (AffineSubspace.mk' (v + b i) (ℝ ∙ w)) (AffineSubspace.self_mem_mk' (v + b i) (ℝ ∙ w)) ?_).subset ?_) ?_
  · rw [AffineSubspace.direction_mk', finrank_span_singleton hw0]
  · rintro _ ⟨t, ⟨ht, htC⟩, rfl⟩
    refine ⟨?_, htC⟩
    change Phi N v b (update p i t) ∈ AffineSubspace.mk' (v + b i) (ℝ ∙ w)
    rw [hPhi t ht, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  · intro t ht t' ht' h
    simp only [hPhi t ht.1, hPhi t' ht'.1] at h
    have := inv_injective (smul_left_injective ℝ hw0 (add_left_cancel h))
    linarith

theorem continuum_le_aleph_of_clouds [Infinite E] (n : ℕ) (a : Fin (n + 2) → E) (C : Fin (n + 2) → Set E)
    (hC : ∀ i, IsCloud (a i) (C i)) (hcov : ⋃ i, C i = Set.univ) :
    (𝔠 : Cardinal.{0}) ≤ ℵ_ n := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨v, hv⟩ := (Set.finite_range a).exists_notMem
  let b : ℕ → E := fun i => if h : i < n + 2 then a ⟨i, h⟩ - v else 0
  let D : ℕ → Set E := fun i => if h : i < n + 2 then C ⟨i, h⟩ else ∅
  have hb : ∀ i < n + 2, b i ≠ 0 := by
    intro i hi h0
    simp only [b, hi, dite_eq_left] at h0
    exact hv ⟨_, sub_eq_zero.1 h0⟩
  obtain ⟨ε, hε0, hε⟩ := exists_eps (n + 2) b hb
  have hA : ∀ i : ℕ, ∃ A : Set ℝ, A ⊆ Ioo 0 ε ∧ (i < n + 2 → #A = ℵ_ i) := by
    intro i
    by_cases hi : i < n + 2
    · have h1 : ℵ_ (i : Ordinal) ≤ #(Ioo (0 : ℝ) ε) := by
        rw [mk_Ioo_real hε0]
        have h2 := Order.succ_le_of_lt hlt
        rw [succ_aleph] at h2
        refine le_trans (aleph_le_aleph.2 ?_) h2
        exact_mod_cast Nat.lt_succ_iff.1 hi
      obtain ⟨A, hA, hc⟩ := le_mk_iff_exists_subset.1 h1
      exact ⟨A, hA, fun _ => hc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hi⟩
  choose A hAs hAc using hA
  obtain ⟨p, hpA, hpD⟩ := kuratowski (n + 2) A hAc (fun i => {p | Phi (n + 2) v b p ∈ D i})
    (by
      intro i hi p hp
      have hD : IsCloud (v + b i) (D i) := by
        simp only [b, D, hi, dite_eq_left, add_sub_cancel]
        exact hC _
      exact (finite_fiber hε hi hD fun j hj => hAs j (hp j hj)).subset
        fun t ht => ⟨hAs i ht.1, ht.2⟩) ⟨0⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (Phi (n + 2) v b p) : Phi (n + 2) v b p ∈ ⋃ i, C i)
  refine hpD i.1 i.2 ?_
  simpa [D] using hi

end Clouds.Proofs
