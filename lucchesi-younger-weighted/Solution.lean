/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LucchesiYounger.Induction

/-!
# The weighted Lucchesi–Younger theorem

The statements of `Challenge.lean`, with proofs from the library `LucchesiYounger`.
-/

public section

namespace LucchesiYounger

variable {V A : Type*} [Fintype V] [Fintype A]

/-- **The weighted Lucchesi–Younger theorem.** There are a dijoin `J` and a family of `k` directed
cuts, given by their shores and with repetitions allowed, such that each arc `a` is in at most `w a`
cuts of the family and the weight of `J` is `k`. By the easy inequality both are optimal, as stated
in `weighted_min_max`. -/
theorem weighted (tail head : A → V) (w : A → ℕ) :
    ∃ (J : Finset A) (k : ℕ) (X : Fin k → Set V),
      IsDijoin tail head J ∧
      (∀ i, IsShore tail head (X i)) ∧
      (∀ a, load tail head X a ≤ w a) ∧
      (∑ a ∈ J, w a) = k := by
  obtain ⟨J, k, X, hJ, hX, hk⟩ := exists_witnesses tail head w
  exact ⟨J, k, X, hJ, hX.1, hX.2, hk⟩

/-- The min-max form: the minimum weight of a dijoin is the maximum size of a family of directed
cuts in which each arc `a` is at most `w a` times. Both are attained. -/
theorem weighted_min_max (tail head : A → V) (w : A → ℕ) :
    ∃ m : ℕ,
      IsLeast {c | ∃ J : Finset A, IsDijoin tail head J ∧ (∑ a ∈ J, w a) = c} m ∧
      IsGreatest {k | ∃ X : Fin k → Set V, (∀ i, IsShore tail head (X i)) ∧
        ∀ a, load tail head X a ≤ w a} m := by
  obtain ⟨J, k, X, hJ, hX, hw, hk⟩ := weighted tail head w
  refine ⟨k, ⟨⟨J, hJ, hk⟩, ?_⟩, ⟨X, hX, hw⟩, ?_⟩
  · rintro _ ⟨H, hH, rfl⟩
    exact weak_duality hH hX hw
  · rintro q ⟨Y, hY, hYw⟩
    exact hk ▸ weak_duality hJ hY hYw

omit [Fintype V] in
/-- For capacities one, a family respects the capacities if and only if its cuts are pairwise
disjoint. -/
theorem load_le_one_iff {k : ℕ} {tail head : A → V} {X : Fin k → Set V} :
    (∀ a, load tail head X a ≤ 1) ↔
      Pairwise fun i j => Disjoint (cut tail head (X i)) (cut tail head (X j)) := by
  classical
  constructor
  · intro h i j hij
    rw [Finset.disjoint_left]
    intro a hi hj
    have := h a
    unfold load at this
    exact hij (Finset.card_le_one.1 this i (by simpa using hi) j (by simpa using hj))
  · intro h a
    unfold load
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    by_contra hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact Finset.disjoint_left.1 (h hij) hi hj

/-- **The Lucchesi–Younger theorem.** The minimum size of a dijoin is the maximum number of pairwise
disjoint directed cuts. -/
theorem unweighted (tail head : A → V) :
    ∃ m : ℕ,
      IsLeast {c | ∃ J : Finset A, IsDijoin tail head J ∧ J.card = c} m ∧
      IsGreatest {k | ∃ X : Fin k → Set V, (∀ i, IsShore tail head (X i)) ∧
        Pairwise fun i j => Disjoint (cut tail head (X i)) (cut tail head (X j))} m := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, load_le_one_iff] using
    weighted_min_max tail head fun _ => 1

end LucchesiYounger
