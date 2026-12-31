/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Halving a set at a median

In a σ-algebra without atoms, a set can be divided into two halves separated by a median.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace GaboriauLyons

variable {X : Type*}

theorem quantile [m0 : MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {g : X → ℝ}
    (hg : Measurable g) {t : ℝ≥0∞} (h0 : 0 < t) (h1 : t < ν univ) :
    ∃ c, ν {x | g x < c} ≤ t ∧ t ≤ ν {x | g x ≤ c} := by
  have mlt : ∀ c, MeasurableSet {x | g x < c} := fun c => measurableSet_lt hg measurable_const
  let S : Set ℝ := {c | ν {x | g x < c} ≤ t}
  have mono : ∀ {a b : ℝ}, a ≤ b → {x | g x < a} ⊆ {x | g x < b} :=
    fun h x hx => lt_of_lt_of_le hx h
  have hne : S.Nonempty := by
    have ht : Tendsto (fun n : ℕ => ν {x | g x < -(n : ℝ)}) atTop
        (𝓝 (ν (⋂ n : ℕ, {x | g x < -(n : ℝ)}))) :=
      tendsto_measure_iInter_atTop (fun n => (mlt _).nullMeasurableSet)
        (fun a b h => mono (by simpa using h)) ⟨0, measure_ne_top _ _⟩
    have he : ⋂ n : ℕ, {x | g x < -(n : ℝ)} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-g x)
      have : g x < -(n : ℝ) := mem_iInter.1 hx n
      linarith
    rw [he, measure_empty] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds h0)).exists
    exact ⟨_, hn.le⟩
  have hbd : BddAbove S := by
    have ht : Tendsto (fun n : ℕ => ν {x | g x < (n : ℝ)}) atTop
        (𝓝 (ν (⋃ n : ℕ, {x | g x < (n : ℝ)}))) :=
      tendsto_measure_iUnion_atTop fun a b h => mono (by simpa using h)
    have he : ⋃ n : ℕ, {x | g x < (n : ℝ)} = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_gt (g x))
    rw [he] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds h1)).exists
    refine ⟨n, fun c hc => ?_⟩
    by_contra h
    exact absurd ((measure_mono (mono (not_le.1 h).le)).trans hc) (not_le.2 hn)
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  refine ⟨sSup S, ?_, ?_⟩
  · have ht : Tendsto (fun n : ℕ => ν {x | g x < sSup S - 1 / ((n : ℝ) + 1)}) atTop
        (𝓝 (ν (⋃ n : ℕ, {x | g x < sSup S - 1 / ((n : ℝ) + 1)}))) :=
      tendsto_measure_iUnion_atTop fun a b h =>
        mono (sub_le_sub_left (Nat.one_div_le_one_div h) _)
    have he : ⋃ n : ℕ, {x | g x < sSup S - 1 / ((n : ℝ) + 1)} = {x | g x < sSup S} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ => by linarith [hpos n], fun h => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, by linarith⟩
    rw [he] at ht
    refine le_of_tendsto' ht fun n => ?_
    obtain ⟨c, hc, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) (hpos n))
    exact (measure_mono (mono hlt.le)).trans hc
  · have ht : Tendsto (fun n : ℕ => ν {x | g x < sSup S + 1 / ((n : ℝ) + 1)}) atTop
        (𝓝 (ν (⋂ n : ℕ, {x | g x < sSup S + 1 / ((n : ℝ) + 1)}))) :=
      tendsto_measure_iInter_atTop (fun n => (mlt _).nullMeasurableSet)
        (fun a b h => mono (by gcongr)) ⟨0, measure_ne_top _ _⟩
    have he : ⋂ n : ℕ, {x | g x < sSup S + 1 / ((n : ℝ) + 1)} = {x | g x ≤ sSup S} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h => le_of_forall_pos_lt_add fun ε hε => ?_, fun h n => by linarith [hpos n]⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    rw [he] at ht
    refine ge_of_tendsto' ht fun n => ?_
    by_contra h
    have := le_csSup hbd (show sSup S + 1 / ((n : ℝ) + 1) ∈ S from (not_le.1 h).le)
    linarith [hpos n]

variable {ℬ : MeasurableSpace X} [m0 : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem exists_sub (hle : ℬ ≤ m0) {f : X → ℝ} (hf : Measurable[ℬ] f)
    (hf0 : ∀ c, μ (f ⁻¹' {c}) = 0) {A : Set X} (hA : MeasurableSet[ℬ] A) {t : ℝ≥0∞}
    (ht : t ≤ μ A) : ∃ B ⊆ A, MeasurableSet[ℬ] B ∧ μ B = t := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact ⟨A, subset_rfl, hA, rfl⟩
  rcases eq_or_ne t 0 with rfl | h0
  · exact ⟨∅, empty_subset _, @MeasurableSet.empty _ ℬ, measure_empty⟩
  obtain ⟨c, h1, h2⟩ := quantile (ν := μ.restrict A) (hf.mono hle le_rfl) (pos_iff_ne_zero.2 h0)
    (by simpa using ht)
  have mB : MeasurableSet[ℬ] {x | f x < c} := hf measurableSet_Iio
  have mB' : MeasurableSet[ℬ] {x | f x ≤ c} := hf measurableSet_Iic
  refine ⟨{x | f x < c} ∩ A, inter_subset_right, mB.inter hA, ?_⟩
  rw [Measure.restrict_apply (hle _ mB)] at h1
  rw [Measure.restrict_apply (hle _ mB')] at h2
  refine le_antisymm h1 (h2.trans ?_)
  have : {x | f x ≤ c} ∩ A ⊆ ({x | f x < c} ∩ A) ∪ f ⁻¹' {c} := fun x hx => by
    rcases lt_or_eq_of_le (show f x ≤ c from hx.1) with h | h
    exacts [Or.inl ⟨h, hx.2⟩, Or.inr h]
  exact (measure_mono this).trans ((measure_union_le _ _).trans (by rw [hf0, add_zero]))

/-- `Y` is divided into two halves separated by a median of `f`. -/
theorem exists_halves (hle : ℬ ≤ m0) {f : X → ℝ} (hf : Measurable[ℬ] f)
    (hf0 : ∀ c, μ (f ⁻¹' {c}) = 0) {Y : Set X} (hY : MeasurableSet[ℬ] Y) (hY0 : μ Y ≠ 0)
    {h : X → ℝ} (hh : Measurable[ℬ] h) :
    ∃ C ⊆ Y, MeasurableSet[ℬ] C ∧ μ C = μ Y / 2 ∧ μ (Y \ C) = μ Y / 2 ∧
      ∃ m, (∀ y ∈ C, m ≤ h y) ∧ ∀ y ∈ Y \ C, h y ≤ m := by
  have hYt := measure_ne_top μ Y
  obtain ⟨m, h1, h2⟩ := quantile (ν := μ.restrict Y) (t := μ Y / 2) (hh.mono hle le_rfl)
    (ENNReal.half_pos hY0) (by simpa using ENNReal.half_lt_self hY0 hYt)
  have n1 : MeasurableSet[ℬ] {x | h x < m} := hh measurableSet_Iio
  have n2 : MeasurableSet[ℬ] {x | h x ≤ m} := hh measurableSet_Iic
  have m1 : MeasurableSet[ℬ] ({x | h x < m} ∩ Y) := (hh measurableSet_Iio).inter hY
  have m2 : MeasurableSet[ℬ] (h ⁻¹' {m} ∩ Y) := (hh (measurableSet_singleton m)).inter hY
  rw [Measure.restrict_apply (hle _ n1)] at h1
  rw [Measure.restrict_apply (hle _ n2)] at h2
  have hs : {x | h x ≤ m} ∩ Y = ({x | h x < m} ∩ Y) ∪ (h ⁻¹' {m} ∩ Y) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_preimage, mem_singleton_iff,
      le_iff_lt_or_eq]
    tauto
  have hd : Disjoint ({x | h x < m} ∩ Y) (h ⁻¹' {m} ∩ Y) :=
    disjoint_left.2 fun x hx hx' => (ne_of_lt hx.1) hx'.1
  rw [hs, measure_union hd (hle _ m2)] at h2
  obtain ⟨B, hB, mB, hBμ⟩ := exists_sub hle hf hf0 m2 (tsub_le_iff_left.2 h2)
  set L := ({x | h x < m} ∩ Y) ∪ B
  have mL : MeasurableSet[ℬ] L := m1.union mB
  have hLY : L ⊆ Y := union_subset inter_subset_right (hB.trans inter_subset_right)
  have hL : μ L = μ Y / 2 := by
    rw [measure_union (hd.mono_right hB) (hle _ mB), hBμ, add_tsub_cancel_of_le h1]
  have hC : μ (Y \ L) = μ Y / 2 := by
    rw [measure_sdiff hLY (hle _ mL).nullMeasurableSet (measure_ne_top _ _), hL]
    exact ENNReal.sub_half hYt
  refine ⟨Y \ L, sdiff_subset, hY.diff mL, hC, by rw [sdiff_sdiff_cancel_left hLY, hL], m, ?_, ?_⟩
  · intro y hy
    by_contra hlt
    exact hy.2 (Or.inl ⟨not_le.1 hlt, hy.1⟩)
  · intro y hy
    rw [sdiff_sdiff_cancel_left hLY] at hy
    rcases hy with hy | hy
    exacts [le_of_lt hy.1, le_of_eq (hB hy).1]

end GaboriauLyons
