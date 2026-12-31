/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Statement

@[expose] public section

/-!
# Almost invariant vectors and invariant means

If a countable group has no invariant mean, then it has no almost invariant unit vectors in `ℓ²`.
-/

open Set Filter Topology
open scoped ENNReal

namespace GaboriauLyons
variable {Γ : Type*} [Group Γ]

/-- Almost invariant densities in `ℓ¹` give an invariant mean (Reiter's criterion). -/
theorem amenable_of_reiter [Countable Γ]
    (h : ∀ (S : Finset Γ) (ε : ℝ≥0∞), 0 < ε → ∃ f : Γ → ℝ≥0∞, ∑' x, f x = 1 ∧
      ∀ s ∈ S, ∑' x, (f (s * x) - f x) ≤ ε) : Amenable Γ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  have hpos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => by simp
  choose f hf1 hf2 using fun n : ℕ => h ((Finset.range n).image e) _ (hpos n)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  let φ : Set Γ → ℕ → ℝ≥0∞ := fun A n => ∑' x, A.indicator (f n) x
  have hlim : ∀ A, ∃ m, Tendsto (φ A) U (𝓝 m) := fun A => by
    obtain ⟨m, -, hm⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (φ A)) (by simp)
    exact ⟨m, hm⟩
  choose m hm using hlim
  have hle : ∀ (g : Γ) (A : Set Γ), m ((g * ·) '' A) ≤ m A := by
    intro g A
    have h0 : Tendsto (fun n : ℕ => φ A n + (n : ℝ≥0∞)⁻¹) U (𝓝 (m A + 0)) :=
      (hm A).add (ENNReal.tendsto_inv_nat_nhds_zero.mono_left Nat.hyperfilter_le_atTop)
    rw [add_zero] at h0
    refine le_of_tendsto_of_tendsto (hm _) h0 ?_
    obtain ⟨k, hk⟩ := he g
    have hev : ∀ᶠ n : ℕ in U, k < n := Nat.hyperfilter_le_atTop (eventually_gt_atTop k)
    filter_upwards [hev] with n hn
    have h1 : φ ((g * ·) '' A) n = ∑' x, A.indicator (fun x => f n (g * x)) x := by
      simp only [φ]
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ A <;> simp [indicator, hx]
    rw [h1]
    calc _ ≤ ∑' x, (A.indicator (f n) x + (f n (g * x) - f n x)) := by
            refine tsum_le_tsum fun x => ?_
            by_cases hx : x ∈ A <;> simp [hx, le_add_tsub]
      _ = φ A n + ∑' x, (f n (g * x) - f n x) := tsum_add
      _ ≤ _ := by
          gcongr
          exact hf2 n g (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩)
  refine ⟨m, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hm univ) ?_
    simp only [φ, indicator_univ, hf1]; exact tendsto_const_nhds
  · intro A B hAB
    refine tendsto_nhds_unique (hm _) (((hm A).add (hm B)).congr fun n => ?_)
    simp only [φ]
    rw [← tsum_add]
    refine tsum_congr fun x => ?_
    rw [indicator_union_of_disjoint hAB]
  · intro g A
    refine le_antisymm (hle g A) ?_
    have := hle g⁻¹ ((g * ·) '' A)
    simpa only [image_image, inv_mul_cancel_left, image_id'] using this

/-- Translation on `ℓ²(Γ)`. -/
noncomputable def tr (s : Γ) (g : lp (fun _ : Γ => ℝ) 2) : lp (fun _ : Γ => ℝ) 2 :=
  ⟨fun x => g (s⁻¹ * x), by
    have := lp.memℓp g
    rw [memℓp_gen_iff (by norm_num)] at this ⊢
    exact (Equiv.mulLeft s⁻¹).summable_iff.2 this⟩

@[simp] lemma tr_apply (s : Γ) (g : lp (fun _ : Γ => ℝ) 2) (x : Γ) : tr s g x = g (s⁻¹ * x) := rfl

omit [Group Γ] in
lemma norm_sq_eq (g : lp (fun _ : Γ => ℝ) 2) : ‖g‖ ^ 2 = ∑' x, g x ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
  simpa using this

omit [Group Γ] in
lemma summable_sq (g : lp (fun _ : Γ => ℝ) 2) : Summable fun x => g x ^ 2 := by
  have := lp.memℓp g
  rw [memℓp_gen_iff (by norm_num)] at this
  simpa using this

lemma norm_tr (s : Γ) (g : lp (fun _ : Γ => ℝ) 2) : ‖tr s g‖ = ‖g‖ := by
  have : ‖tr s g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact (Equiv.mulLeft s⁻¹).tsum_eq fun x => g x ^ 2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- If there is no invariant mean, some finite set moves every unit vector by a fixed amount. -/
theorem exists_gap [Countable Γ] (hna : ¬ Amenable Γ) :
    ∃ (S : Finset Γ) (d : ℝ), 0 < d ∧ ∀ g : lp (fun _ : Γ => ℝ) 2, ‖g‖ = 1 →
      ∃ s ∈ S, d ≤ ‖tr s g - g‖ := by
  classical
  by_contra hcon
  push Not at hcon
  refine hna (amenable_of_reiter fun S ε hε => ?_)
  obtain ⟨t, ht0, htε⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal (3 * t) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε'
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ε.toReal / 3, by have := ENNReal.toReal_pos hε.ne' hε'; positivity, ?_⟩
      rw [mul_div_cancel₀ _ (by norm_num), ENNReal.ofReal_toReal hε']
  obtain ⟨g, hg1, hg⟩ := hcon (S.image (·⁻¹)) t ht0
  have hs := summable_sq g
  have hsum : ∑' x, g x ^ 2 = 1 := by rw [← norm_sq_eq, hg1]; norm_num
  refine ⟨fun x => ENNReal.ofReal (g x ^ 2), ?_, fun s hsS => ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => sq_nonneg _) hs, hsum, ENNReal.ofReal_one]
  · have hd := hg s⁻¹ (Finset.mem_image_of_mem _ hsS)
    set k := tr s⁻¹ g - g with hk
    have hkx : ∀ x, k x = g (s * x) - g x := fun x => by simp [hk]
    have hs' : Summable fun x => g (s * x) ^ 2 := (Equiv.mulLeft s).summable_iff.2 hs
    have hsum' : ∑' x, g (s * x) ^ 2 = 1 := by
      rw [← hsum]; exact (Equiv.mulLeft s).tsum_eq fun x => g x ^ 2
    have hks := summable_sq k
    have hS : Summable fun x => k x ^ 2 / (2 * t) + t * (g (s * x) ^ 2 + g x ^ 2) :=
      (hks.div_const _).add ((hs'.add hs).mul_left t)
    calc ∑' x, (ENNReal.ofReal (g (s * x) ^ 2) - ENNReal.ofReal (g x ^ 2))
        ≤ ∑' x, ENNReal.ofReal (k x ^ 2 / (2 * t) + t * (g (s * x) ^ 2 + g x ^ 2)) := by
          refine tsum_le_tsum fun x => ?_
          rw [← ENNReal.ofReal_sub _ (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hkx, ← sub_nonneg]
          have : (g (s * x) - g x) ^ 2 / (2 * t) + t * (g (s * x) ^ 2 + g x ^ 2) -
              (g (s * x) ^ 2 - g x ^ 2) =
              ((g (s * x) - g x) - t * (g (s * x) + g x)) ^ 2 / (2 * t) +
                t / 2 * (g (s * x) - g x) ^ 2 := by
            field_simp; ring
          rw [this]; positivity
      _ = ENNReal.ofReal (‖k‖ ^ 2 / (2 * t) + t * 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hS,
            (hks.div_const _).tsum_add ((hs'.add hs).mul_left t), tsum_div_const, tsum_mul_left,
            hs'.tsum_add hs, hsum, hsum', ← norm_sq_eq]
          norm_num
      _ ≤ ENNReal.ofReal (3 * t) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : ‖k‖ ^ 2 ≤ t ^ 2 := by gcongr
          have : ‖k‖ ^ 2 / (2 * t) ≤ t := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
      _ ≤ ε := htε

end GaboriauLyons
