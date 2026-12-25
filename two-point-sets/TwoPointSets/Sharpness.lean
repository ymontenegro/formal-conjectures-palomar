/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoPointSets.Main
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# The hypotheses are needed

The unit circle has cardinal `𝔠`, meets every line in at most two points and does not extend to a
two-point set. No set meets every line in exactly one point.
-/

@[expose] public section

open Cardinal

namespace TwoPointSets.Proofs

theorem two_lt_encard_iff {α : Type*} {s : Set α} :
    2 < s.encard ↔ ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro h
    have h3 : (3 : ℕ∞) ≤ s.encard := by
      have := Order.add_one_le_of_lt h
      rwa [two_add_one_eq_three] at this
    obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.1 ht
    exact ⟨a, b, c, hts (by simp), hts (by simp), hts (by simp), hab, hac, hbc⟩
  · rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    have h3 : ({a, b, c} : Set α).encard = 3 :=
      Set.encard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hsub : ({a, b, c} : Set α) ⊆ s := by
      rintro x (rfl | rfl | rfl)
      exacts [ha, hb, hc]
    exact lt_of_lt_of_le (by norm_num) (h3 ▸ Set.encard_le_encard hsub)

/-- The line through `p` with direction `v`. -/
noncomputable def line (p v : Plane) : AffineSubspace ℝ Plane := AffineSubspace.mk' p (ℝ ∙ v)

theorem isLine_line (p : Plane) {v : Plane} (hv : v ≠ 0) : IsLine (line p v) := by
  rw [IsLine, line, AffineSubspace.direction_mk', finrank_span_singleton hv]

theorem mem_line {p v x : Plane} : x ∈ line p v ↔ ∃ c : ℝ, c • v = x - p := by
  rw [line, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]

/-- The points of the vertical line through `(a, 0)` have abscissa `a`. -/
theorem abscissa_of_mem {a : ℝ} {x : Plane} (h : x ∈ line !₂[a, 0] !₂[0, 1]) : x 0 = a := by
  obtain ⟨c, hc⟩ := mem_line.1 h
  have := congrFun (congrArg WithLp.ofLp hc) 0
  simp at this
  linarith

theorem vertical_ne_zero : (!₂[0, 1] : Plane) ≠ 0 := fun h => by
  have := congrFun (congrArg WithLp.ofLp h) 1
  simp at this

/-- A line meets the unit circle in at most two points. -/
theorem circle_le_two (L : AffineSubspace ℝ Plane) (hL : IsLine L) :
    ((L : Set Plane) ∩ Metric.sphere 0 1).encard ≤ 2 := by
  by_contra h
  rw [not_le, two_lt_encard_iff] at h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h
  have hco : EuclideanGeometry.Cospherical ({a, b, c} : Set Plane) := by
    refine ⟨0, 1, ?_⟩
    rintro x (rfl | rfl | rfl)
    exacts [ha.2, hb.2, hc.2]
  refine affineIndependent_iff_not_collinear_set.1 (hco.affineIndependent_of_ne hab hac hbc) ?_
  refine (collinear_iff_of_mem (p₀ := a) (by simp)).2 ⟨b - a, ?_⟩
  have hd := direction_eq_span hL (AffineSubspace.vsub_mem_direction hb.1 ha.1)
    (vsub_ne_zero.2 hab.symm)
  rintro x hx
  have hxL : x ∈ L := by
    rcases hx with rfl | rfl | rfl
    exacts [ha.1, hb.1, hc.1]
  have := AffineSubspace.vsub_mem_direction hxL ha.1
  rw [hd, Submodule.mem_span_singleton] at this
  obtain ⟨r, hr⟩ := this
  exact ⟨r, by rw [← vsub_eq_sub, hr, vsub_vadd]⟩

/-- The unit circle is not contained in a two-point set. -/
theorem circle_not_extendable (M : Set Plane) (hM : Metric.sphere 0 1 ⊆ M) :
    ¬ ∀ L : AffineSubspace ℝ Plane, IsLine L → ((L : Set Plane) ∩ M).encard = 2 := by
  intro h
  have h1 := h _ (isLine_line !₂[2, 0] vertical_ne_zero)
  obtain ⟨q, hq, hqM⟩ : ((line !₂[2, 0] !₂[0, 1] : Set Plane) ∩ M).Nonempty := by
    rw [← Set.encard_ne_zero, h1]; norm_num
  have hq0 : q 0 = 2 := abscissa_of_mem hq
  have hn : 2 ≤ ‖q‖ := by simpa [hq0] using PiLp.norm_apply_le q 0
  have hpos : 0 < ‖q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.1 hpos
  have hu : ‖(‖q‖⁻¹ • q)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have h2 := h _ (isLine_line 0 hqne)
  have h3 : 2 < ((line 0 q : Set Plane) ∩ M).encard := by
    rw [two_lt_encard_iff]
    have hune : ‖q‖⁻¹ • q ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    refine ⟨q, ‖q‖⁻¹ • q, -(‖q‖⁻¹ • q), ⟨mem_line.2 ⟨1, by simp⟩, hqM⟩,
      ⟨mem_line.2 ⟨‖q‖⁻¹, by simp⟩, hM (by simpa using hu)⟩,
      ⟨mem_line.2 ⟨-‖q‖⁻¹, by simp⟩, hM (by simpa using hu)⟩, ?_, ?_, ?_⟩
    · intro e; rw [← e] at hu; linarith
    · intro e
      have := congrArg norm e
      rw [norm_neg, hu] at this; linarith
    · intro e
      have e2 : (2 : ℝ) • (‖q‖⁻¹ • q) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
      exact hune ((smul_eq_zero.1 e2).resolve_left two_ne_zero)
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem mk_circle : #(Metric.sphere (0 : Plane) 1) = 𝔠 := by
  refine le_antisymm ((mk_set_le _).trans (mk_plane_le.trans mk_real.le)) ?_
  by_contra h
  obtain ⟨M, hAM, hM⟩ := extension _ (not_le.1 h) circle_le_two
  exact circle_not_extendable M hAM hM

/-- The hypothesis `#A < 𝔠` in `extension` cannot be weakened to `#A ≤ 𝔠`. -/
theorem exists_not_extendable :
    ∃ A : Set Plane, #A = 𝔠 ∧
      (∀ L : AffineSubspace ℝ Plane, IsLine L → ((L : Set Plane) ∩ A).encard ≤ 2) ∧
      ¬ ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
        ((L : Set Plane) ∩ M).encard = 2 :=
  ⟨Metric.sphere 0 1, mk_circle, circle_le_two,
    fun ⟨M, hAM, hM⟩ => circle_not_extendable M hAM hM⟩

/-- No set meets every line in exactly one point. -/
theorem no_one_point_set :
    ¬ ∃ M : Set Plane, ∀ L : AffineSubspace ℝ Plane, IsLine L →
      ((L : Set Plane) ∩ M).encard = 1 := by
  rintro ⟨M, h⟩
  have key : ∀ a : ℝ, ∃ q ∈ M, q 0 = a := by
    intro a
    obtain ⟨q, hq⟩ := Set.encard_eq_one.1 (h _ (isLine_line !₂[a, 0] vertical_ne_zero))
    have : q ∈ (line !₂[a, 0] !₂[0, 1] : Set Plane) ∩ M := hq ▸ rfl
    exact ⟨q, this.2, abscissa_of_mem this.1⟩
  obtain ⟨p, hp, hp0⟩ := key 0
  obtain ⟨q, hq, hq1⟩ := key 1
  have hpq : p ≠ q := by rintro rfl; rw [hp0] at hq1; exact zero_ne_one hq1
  have h1 := h _ (isLine_line p (sub_ne_zero.2 hpq.symm))
  exact hpq (Set.encard_le_one_iff.1 h1.le p q ⟨mem_line.2 ⟨0, by simp⟩, hp⟩
    ⟨mem_line.2 ⟨1, by simp⟩, hq⟩)

end TwoPointSets.Proofs
