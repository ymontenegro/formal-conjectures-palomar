/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Matching along open edges

Two sets of equal measure are matched, up to null sets, by the open edges of a family whose
probabilities have infinite sum, if the action is mixing in the sense of the hypothesis `hmix`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GaboriauLyons

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- The sets that are still free after the first `i` steps. -/
def free (γ : ℕ → Γ) (O : ℕ → Set X) (A B : Set X) : ℕ → Set X × Set X
  | 0 => (A, B)
  | i + 1 =>
    let P := free γ O A B i
    let S := P.1 ∩ (γ i • ·) ⁻¹' P.2 ∩ O i
    (P.1 \ S, P.2 \ ((γ i)⁻¹ • ·) ⁻¹' S)

/-- The points matched at step `i`. -/
def matched (γ : ℕ → Γ) (O : ℕ → Set X) (A B : Set X) (i : ℕ) : Set X :=
  (free γ O A B i).1 ∩ (γ i • ·) ⁻¹' (free γ O A B i).2 ∩ O i

theorem free_anti (γ : ℕ → Γ) (O : ℕ → Set X) (A B : Set X) :
    Antitone (fun i => (free γ O A B i).1) ∧ Antitone (fun i => (free γ O A B i).2) :=
  ⟨antitone_nat_of_succ_le fun _ => sdiff_subset, antitone_nat_of_succ_le fun _ => sdiff_subset⟩

theorem exhaust {P M : ℕ → Set X} (hM : ∀ i, M i ⊆ P i) (hP : ∀ i, P (i + 1) = P i \ M i) :
    Pairwise (Function.onFun Disjoint M) ∧ P 0 \ ⋃ i, M i = ⋂ i, P i := by
  have anti : Antitone P := antitone_nat_of_succ_le fun i => by rw [hP]; exact sdiff_subset
  constructor
  · refine (pairwise_disjoint_on M).2 fun i j hij => ?_
    refine disjoint_left.2 fun x hi hj => ?_
    have h := anti (Nat.succ_le_of_lt hij) (hM j hj)
    rw [Nat.succ_eq_add_one, hP] at h
    exact h.2 hi
  · ext x
    simp only [mem_sdiff, mem_iUnion, not_exists, mem_iInter]
    refine ⟨fun h i => ?_, fun h => ⟨h 0, fun i hi => ?_⟩⟩
    · induction i with
      | zero => exact h.1
      | succ i ih => rw [hP]; exact ⟨ih, h.2 i⟩
    · have := h (i + 1)
      rw [hP] at this
      exact this.2 hi

theorem exists_matching [m0 : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ)
    (𝒜 : ℕ → MeasurableSpace X) (h𝒜 : Monotone 𝒜) (hle : ∀ i, 𝒜 i ≤ m0)
    (hinv : ∀ i (g : Γ) s, MeasurableSet[𝒜 i] s → MeasurableSet[𝒜 i] ((g • ·) ⁻¹' s))
    (γ : ℕ → Γ) (p : ℕ → ℝ≥0∞) (O : ℕ → Set X) (hO : ∀ i, MeasurableSet[𝒜 (i + 1)] (O i))
    (hind : ∀ i s, MeasurableSet[𝒜 i] s → μ (s ∩ O i) = μ s * p i)
    (hmix : ∀ S T, MeasurableSet S → MeasurableSet T → μ S ≠ 0 → μ T ≠ 0 →
      ∑' i, μ (S ∩ (γ i • ·) ⁻¹' T) * p i = ∞)
    {A B : Set X} (hA : MeasurableSet[𝒜 0] A) (hB : MeasurableSet[𝒜 0] B) (hAB : μ A = μ B) :
    ∃ S : ℕ → Set X, (∀ i, MeasurableSet[𝒜 (i + 1)] (S i)) ∧ (∀ i, S i ⊆ A ∩ O i) ∧
      (∀ i, ((γ i)⁻¹ • ·) ⁻¹' S i ⊆ B) ∧ Pairwise (Function.onFun Disjoint S) ∧
      Pairwise (Function.onFun Disjoint fun i => ((γ i)⁻¹ • ·) ⁻¹' S i) ∧
      μ (A \ ⋃ i, S i) = 0 ∧ μ (B \ ⋃ i, ((γ i)⁻¹ • ·) ⁻¹' S i) = 0 := by
  set F := free γ O A B
  set S := matched γ O A B
  have hF : ∀ i, MeasurableSet[𝒜 i] (F i).1 ∧ MeasurableSet[𝒜 i] (F i).2 ∧
      MeasurableSet[𝒜 (i + 1)] (S i) := by
    have key : ∀ i, MeasurableSet[𝒜 i] (F i).1 → MeasurableSet[𝒜 i] (F i).2 →
        MeasurableSet[𝒜 (i + 1)] (S i) := fun i h1 h2 =>
      (h𝒜 i.le_succ _ (h1.inter (hinv i _ _ h2))).inter (hO i)
    intro i
    induction i with
    | zero => exact ⟨hA, hB, key 0 hA hB⟩
    | succ i ih =>
      have h1 : MeasurableSet[𝒜 (i + 1)] (F (i + 1)).1 := (h𝒜 i.le_succ _ ih.1).diff ih.2.2
      have h2 : MeasurableSet[𝒜 (i + 1)] (F (i + 1)).2 :=
        (h𝒜 i.le_succ _ ih.2.1).diff (hinv _ _ _ ih.2.2)
      exact ⟨h1, h2, key _ h1 h2⟩
  have hS0 : ∀ i, MeasurableSet (S i) := fun i => hle _ _ (hF i).2.2
  set S' : ℕ → Set X := fun i => ((γ i)⁻¹ • ·) ⁻¹' S i
  have hS'0 : ∀ i, MeasurableSet (S' i) := fun i => (hmp _).measurable (hS0 i)
  have hSF : ∀ i, S i ⊆ (F i).1 := fun i x hx => hx.1.1
  have hSF' : ∀ i, S' i ⊆ (F i).2 := fun i x hx => by
    have : γ i • (γ i)⁻¹ • x ∈ (F i).2 := hx.1.2
    simpa using this
  obtain ⟨dA, eA⟩ := exhaust hSF fun i => rfl
  obtain ⟨dB, eB⟩ := exhaust hSF' fun i => rfl
  obtain ⟨aA, aB⟩ := free_anti γ O A B
  have sA : ⋃ i, S i ⊆ A := iUnion_subset fun i => (hSF i).trans (aA (Nat.zero_le i))
  have sB : ⋃ i, S' i ⊆ B := iUnion_subset fun i => (hSF' i).trans (aB (Nat.zero_le i))
  have hsum : μ (⋃ i, S i) = μ (⋃ i, S' i) := by
    rw [measure_iUnion dA hS0, measure_iUnion dB hS'0]
    exact tsum_congr fun i => ((hmp _).measure_preimage (hS0 i).nullMeasurableSet).symm
  have heq : μ (A \ ⋃ i, S i) = μ (B \ ⋃ i, S' i) := by
    rw [measure_sdiff sA (MeasurableSet.iUnion hS0).nullMeasurableSet (measure_ne_top _ _),
      measure_sdiff sB (MeasurableSet.iUnion hS'0).nullMeasurableSet (measure_ne_top _ _), hAB,
        hsum]
  have hz : μ (A \ ⋃ i, S i) = 0 := by
    by_contra h
    have h' : μ (B \ ⋃ i, S' i) ≠ 0 := heq ▸ h
    have mA := (hle 0 _ hA).diff (MeasurableSet.iUnion hS0)
    have mB := (hle 0 _ hB).diff (MeasurableSet.iUnion hS'0)
    have hinf := hmix _ _ mA mB h h'
    have : ∑' i, μ ((A \ ⋃ i, S i) ∩ (γ i • ·) ⁻¹' (B \ ⋃ i, S' i)) * p i ≤ μ univ := by
      calc _ ≤ ∑' i, μ (S i) := tsum_le_tsum fun i => by
            have hi := hind i _ ((hF i).1.inter (hinv i (γ i) _ (hF i).2.1))
            change _ ≤ μ ((F i).1 ∩ (γ i • ·) ⁻¹' (F i).2 ∩ O i)
            rw [hi]
            gcongr
            · exact fun x hx => mem_iInter.1 (eA.subset hx) i
            · exact fun x hx => mem_iInter.1 (eB.subset hx) i
        _ = μ (⋃ i, S i) := (measure_iUnion dA hS0).symm
        _ ≤ μ univ := measure_mono (subset_univ _)
    rw [hinf] at this
    exact measure_ne_top μ univ (top_le_iff.1 this)
  exact ⟨S, fun i => (hF i).2.2, fun i x hx => ⟨aA (Nat.zero_le i) (hSF i hx), hx.2⟩,
    fun i => (hSF' i).trans (aB (Nat.zero_le i)), dA, dB, hz, heq ▸ hz⟩

end GaboriauLyons
