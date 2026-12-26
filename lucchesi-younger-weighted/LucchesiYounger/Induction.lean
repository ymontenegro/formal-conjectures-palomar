/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LucchesiYounger.WeakDuality
public import LucchesiYounger.EssentialArc

/-!
# The induction

Induction on `∑ a, w a`.
-/

@[expose] public section

namespace LucchesiYounger

variable {V A : Type*} [Fintype V] [Fintype A]

omit [Fintype V] in
theorem sum_lower_lt {w : A → ℕ} {e : A} (he : 0 < w e) : ∑ a, lower w e a < ∑ a, w a := by
  classical
  refine Finset.sum_lt_sum (fun a _ => ?_) ⟨e, Finset.mem_univ e, ?_⟩
  · unfold lower; split_ifs <;> omega
  · simp only [lower, ite_true]; omega

omit [Fintype V] [Fintype A] in
theorem sum_le_sum_lower (w : A → ℕ) (e : A) (J : Finset A) :
    ∑ a ∈ J, w a ≤ ∑ a ∈ J, lower w e a + 1 := by
  classical
  calc ∑ a ∈ J, w a ≤ ∑ a ∈ J, (lower w e a + if a = e then 1 else 0) := by
        refine Finset.sum_le_sum fun a _ => ?_
        unfold lower; split_ifs <;> omega
    _ ≤ ∑ a ∈ J, lower w e a + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        split_ifs <;> omega

/-- A dijoin and a family of shores that respects `w`, with the weight of the dijoin equal to the
size of the family. -/
theorem exists_witnesses (tail head : A → V) (w : A → ℕ) :
    ∃ (J : Finset A) (k : ℕ) (X : Fin k → Set V),
      IsDijoin tail head J ∧ IsPacking tail head w X ∧ (∑ a ∈ J, w a) = k := by
  classical
  induction hW : ∑ a, w a using Nat.strong_induction_on generalizing w with
  | _ W ih =>
    -- `ν` is the maximum size of a family that respects the capacities
    let P : ℕ → Prop := fun k => ∃ X : Fin k → Set V, IsPacking tail head w X
    have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun a => by simp [familyLoad_eq_sum]⟩
    have hbound : ∀ k, P k → k ≤ ∑ a, w a := fun k ⟨X, hX⟩ => by
      simpa using hX.card_le isDijoin_univ
    obtain ⟨ν, ⟨X, hX⟩, hmax⟩ : ∃ ν, P ν ∧ ¬ P (ν + 1) := by
      by_contra hno
      push Not at hno
      have hall : ∀ k, P k := fun k => Nat.rec hP0 (fun n hn => hno n hn) k
      exact absurd (hbound _ (hall (∑ a, w a + 1))) (by omega)
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · exact ⟨_, 0, X, isDijoin_weight_zero hmax, hX,
        Finset.sum_eq_zero fun a ha => (Finset.mem_filter.1 ha).2⟩
    · obtain ⟨e, he, hes⟩ := exists_essential_arc w hν X hX hmax
      obtain ⟨J, k, Y, hJ, hY, hk⟩ := ih _ (hW ▸ sum_lower_lt he) (lower w e) rfl
      have hkν : k < ν := by
        by_contra hle
        exact hes ⟨_, hY.comp (Fin.castLE_injective (not_lt.1 hle))⟩
      have h1 := sum_le_sum_lower w e J
      have h2 := hX.card_le hJ
      rw [Fintype.card_fin] at h2
      exact ⟨J, ν, X, hJ, hX, by omega⟩

end LucchesiYounger
