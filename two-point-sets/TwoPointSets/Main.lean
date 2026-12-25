/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoPointSets.Basic
public import TwoPointSets.Lines
public import Mathlib.Analysis.Real.Cardinality

/-!
# Two-point sets of the plane (Mazurkiewicz, 1914)
-/

@[expose] public section

open Cardinal

namespace TwoPointSets.Proofs

theorem mk_plane_le : #Plane ≤ #ℝ := mk_le_of_finite (K := ℝ)

/-- Prescribed cardinals between `2` and `𝔠` in the plane, starting from a partial set. -/
theorem extension_prescribed (κ : AffineSubspace ℝ Plane → Cardinal.{0})
    (hκ2 : ∀ L, IsLine L → 2 ≤ κ L) (hκc : ∀ L, IsLine L → κ L ≤ 𝔠)
    (A : Set Plane) (hA : #A < 𝔠)
    (hAκ : ∀ L : AffineSubspace ℝ Plane, IsLine L → #↥((L : Set Plane) ∩ A) ≤ κ L) :
    ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
      #↥((L : Set Plane) ∩ M) = κ L := by
  rw [← mk_real] at hA hκc
  exact extension_cardinal mk_plane_le κ hκ2 hκc A hA hAκ

/-- Partial `n`-point sets with fewer than `𝔠` points extend to `n`-point sets, for `2 ≤ n`. -/
theorem extension_n (n : ℕ) (hn : 2 ≤ n) (A : Set Plane) (hA : #A < 𝔠)
    (h : ∀ L : AffineSubspace ℝ Plane, IsLine L → ((L : Set Plane) ∩ A).encard ≤ n) :
    ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
      ((L : Set Plane) ∩ M).encard = n := by
  obtain ⟨M, hAM, hM⟩ := extension_prescribed (fun _ => n) (fun _ _ => by exact_mod_cast hn)
    (fun _ _ => (nat_lt_continuum n).le) A hA
    (fun L hL => toENat_le_natCast.1 (h L hL))
  exact ⟨M, hAM, fun L hL => toENat_eq_natCast.2 (hM L hL)⟩

/-- Partial two-point sets with fewer than `𝔠` points extend to two-point sets. -/
theorem extension (A : Set Plane) (hA : #A < 𝔠)
    (h2 : ∀ L : AffineSubspace ℝ Plane, IsLine L → ((L : Set Plane) ∩ A).encard ≤ 2) :
    ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
      ((L : Set Plane) ∩ M).encard = 2 :=
  extension_n 2 le_rfl A hA h2

/-- Mazurkiewicz (1914): there is a two-point set. -/
theorem mazurkiewicz :
    ∃ M : Set Plane, ∀ L : AffineSubspace ℝ Plane, IsLine L →
      ((L : Set Plane) ∩ M).encard = 2 := by
  obtain ⟨M, -, hM⟩ := extension ∅ (by simpa using Cardinal.continuum_pos) (by simp)
  exact ⟨M, hM⟩

end TwoPointSets.Proofs
