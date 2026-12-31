/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Probabilities of the edges

Every level has infinite mass, and the total kernel is less than one.
-/

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace GaboriauLyons

theorem tsum_le_add_sum {f g : ℕ → ℝ≥0∞} (F : Finset ℕ) (h : ∀ j ∉ F, f j ≤ g j) :
    ∑' j, f j ≤ ∑' j, g j + ∑ j ∈ F, f j := by
  rw [← sum_add_tsum_compl F f, add_comm]
  gcongr
  exact (tsum_le_tsum fun j : ↥(F : Set ℕ)ᶜ => h j j.2).trans
    (tsum_comp_le_tsum_of_injective Subtype.val_injective g)

/-- Truncation at `1` does not make an infinite sum finite. -/
theorem tsum_min_top {a : ℕ → ℝ≥0∞} (ha : ∀ j, a j ≠ ∞) (h : ∑' j, a j = ∞) :
    ∑' j, min (a j) 1 = ∞ := by
  by_contra hne
  have ht := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hne
  have hf : {j | ¬ min (a j) 1 < 1}.Finite := ht.eventually (gt_mem_nhds one_pos)
  have hle := tsum_le_add_sum (f := a) (g := fun j => min (a j) 1) hf.toFinset fun j hj => by
    have hj' : min (a j) 1 < 1 := by simpa using hj
    have : a j ≤ 1 := by
      by_contra h1
      rw [min_eq_right (not_le.1 h1).le] at hj'
      exact lt_irrefl _ hj'
    rw [min_eq_left this]
  rw [h] at hle
  exact ENNReal.add_ne_top.2 ⟨hne, ENNReal.sum_ne_top.2 fun j _ => ha j⟩ (top_le_iff.1 hle)

/-- A uniform variable is at most `p` with probability `p`, for `p ≤ 1`. -/
theorem vol_le {p : ℝ≥0∞} (hp : p ≤ 1) :
    MeasurableSet {t : I | ENNReal.ofReal t ≤ p} ∧ volume {t : I | ENNReal.ofReal t ≤ p} = p := by
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have h1 : p.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  have : {t : I | ENNReal.ofReal t ≤ p} = Iic (⟨p.toReal, ENNReal.toReal_nonneg, h1⟩ : I) := by
    ext t
    change ENNReal.ofReal t ≤ p ↔ (t : ℝ) ≤ p.toReal
    exact ENNReal.ofReal_le_iff_le_toReal hpt
  rw [this]
  exact ⟨measurableSet_Iic, by rw [unitInterval.volume_Iic]; exact ENNReal.ofReal_toReal hpt⟩

variable {Γ : Type*} [Group Γ]

/-- `Γ \ {1}` is enumerated without repetitions and still has infinite mass. -/
theorem exists_enum [Countable Γ] {G : Γ → ℝ≥0∞} (hGt : ∀ s, G s ≠ ∞) (hGi : ∑' s, G s = ∞) :
    ∃ e : ℕ → Γ, (∀ j, e j ≠ 1) ∧ Function.Injective e ∧ ∑' j, G (e j) = ∞ := by
  have hinf : Infinite {s : Γ // s ≠ 1} := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have : Finite Γ := by
      have h1 : ({s : Γ | s ≠ 1}).Finite := hf
      have h2 : (univ : Set Γ) ⊆ {s | s ≠ 1} ∪ {1} := fun s _ => by
        by_cases h : s = 1
        exacts [Or.inr h, Or.inl h]
      exact Set.finite_univ_iff.1 ((h1.union (finite_singleton 1)).subset h2)
    have := Fintype.ofFinite Γ
    rw [tsum_fintype] at hGi
    exact ENNReal.sum_ne_top.2 (fun s _ => hGt s) hGi
  obtain ⟨den⟩ := nonempty_denumerable {s : Γ // s ≠ 1}
  let ee : ℕ ≃ {s : Γ // s ≠ 1} := (@Denumerable.eqv _ den).symm
  let e : ℕ → Γ := fun j => (ee j).1
  have he1 : ∀ j, e j ≠ 1 := fun j => (ee j).2
  have heinj : Function.Injective e := Subtype.val_injective.comp ee.injective
  refine ⟨e, he1, heinj, ?_⟩
  have h1 : ∑' j, G (e j) = ∑' s : {s : Γ // s ≠ 1}, G s.1 := ee.tsum_eq fun s => G s.1
  have h2 : ∑' s, G s ≤ ∑' s : {s : Γ // s ≠ 1}, G s.1 + G 1 := by
    rw [← CompleteLattice.summable.tsum_add_tsum_compl (s := {s : Γ | s ≠ 1})
      CompleteLattice.summable]
    have h3 : ({s : Γ | s ≠ 1})ᶜ = {1} := by ext s; simp
    have h4 : ∑' x : ↑({s : Γ | s ≠ 1})ᶜ, G x = G 1 := by rw [h3, tsum_singleton]
    rw [h4]
    exact le_rfl
  rw [h1]
  by_contra hne
  exact ENNReal.add_ne_top.2 ⟨hne, hGt 1⟩ (top_le_iff.1 (hGi ▸ h2))

/-- The probabilities of the edges `(l, j)`, which go from `x` to `e j • x`. -/
theorem exists_prob {G w : Γ → ℝ≥0∞} {C : ℝ≥0∞} (hCt : C ≠ ∞) (hGt : ∀ s, G s ≠ ∞)
    (hGs : ∀ s, G s⁻¹ = G s) (hGw : ∀ u, ∑' s, G s * w (s * u) ≤ C * w u) {e : ℕ → Γ}
    (heinj : Function.Injective e) (hGe : ∑' j, G (e j) = ∞) :
    ∃ (p : ℕ × ℕ → ℝ≥0∞) (κ : ℝ≥0∞), (∀ c, p c ≤ 1) ∧ (∀ l, ∑' j, p (l, j) = ∞) ∧ κ < 1 ∧
      ∀ u, ∑' c, p c * (w (e c.2 * u) + w ((e c.2)⁻¹ * u)) ≤ κ * w u := by
  let δ : ℝ≥0∞ := (8 * (C + 1))⁻¹
  have hCt' : 8 * (C + 1) ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp [hCt])
  have hC0 : 8 * (C + 1) ≠ 0 := by simp
  have hδ0 : δ ≠ 0 := ENNReal.inv_ne_zero.2 hCt'
  have hδt : δ ≠ ∞ := ENNReal.inv_ne_top.2 hC0
  let dl : ℕ → ℝ≥0∞ := fun l => δ * 2⁻¹ ^ l
  have hdl0 : ∀ l, dl l ≠ 0 := fun l => mul_ne_zero hδ0 (pow_ne_zero _ (by simp))
  have hdlt : ∀ l, dl l ≠ ∞ := fun l => ENNReal.mul_ne_top hδt (ENNReal.pow_ne_top (by simp))
  have hdls : ∑' l, dl l = δ * 2 := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  let p : ℕ × ℕ → ℝ≥0∞ := fun c => min (dl c.1 * G (e c.2)) 1
  have hp1 : ∀ c, p c ≤ 1 := fun c => min_le_right _ _
  have hpi : ∀ l, ∑' j, p (l, j) = ∞ := fun l =>
    tsum_min_top (a := fun j => dl l * G (e j)) (fun j => ENNReal.mul_ne_top (hdlt l) (hGt _))
      (by rw [ENNReal.tsum_mul_left, hGe, ENNReal.mul_top (hdl0 l)])
  let κ : ℝ≥0∞ := δ * 2 * (C + C)
  have hκ : κ < 1 := by
    have h1 : κ * 2 ≤ 1 := by
      calc κ * 2 = δ * (8 * C) := by simp only [κ]; ring
        _ ≤ δ * (8 * (C + 1)) := by gcongr; exact le_self_add
        _ = 1 := ENNReal.inv_mul_cancel hC0 hCt'
    by_contra h
    have h2 : (1 : ℝ≥0∞) * 2 ≤ κ * 2 := by gcongr; exact not_lt.1 h
    exact absurd (h2.trans h1) (by norm_num)
  have hker : ∀ u, ∑' c, p c * (w (e c.2 * u) + w ((e c.2)⁻¹ * u)) ≤ κ * w u := by
    intro u
    have hs : ∑' j, G (e j) * (w (e j * u) + w ((e j)⁻¹ * u)) ≤ (C + C) * w u := by
      calc _ ≤ ∑' s, G s * (w (s * u) + w (s⁻¹ * u)) :=
            tsum_comp_le_tsum_of_injective heinj fun s => G s * (w (s * u) + w (s⁻¹ * u))
        _ = ∑' s, G s * w (s * u) + ∑' s, G s * w (s⁻¹ * u) := by
            simp only [mul_add]; exact tsum_add
        _ = ∑' s, G s * w (s * u) + ∑' s, G s * w (s * u) := by
            congr 1
            rw [← (Equiv.inv Γ).tsum_eq fun s => G s * w (s * u)]
            exact tsum_congr fun s => by simp [hGs]
        _ ≤ C * w u + C * w u := add_le_add (hGw u) (hGw u)
        _ = _ := by ring
    set W : ℕ → ℝ≥0∞ := fun j => w (e j * u) + w ((e j)⁻¹ * u)
    have h1 : ∀ l, ∑' j, p (l, j) * W j ≤ dl l * ∑' j, G (e j) * W j := fun l => by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j => ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (min_le_left _ _) _
    have h2 : ∑' c : ℕ × ℕ, p c * W c.2 = ∑' l, ∑' j, p (l, j) * W j :=
      tsum_prod' (f := fun c : ℕ × ℕ => p c * W c.2)
    calc ∑' c : ℕ × ℕ, p c * W c.2 ≤ ∑' l, dl l * ∑' j, G (e j) * W j :=
          h2.le.trans (tsum_le_tsum h1)
      _ = δ * 2 * ∑' j, G (e j) * W j := by rw [ENNReal.tsum_mul_right, hdls]
      _ ≤ δ * 2 * ((C + C) * w u) := by gcongr
      _ = κ * w u := by simp only [κ]; ring
  exact ⟨p, κ, hp1, hpi, hκ, hker⟩

end GaboriauLyons
