module

import GraphChallenge

/-! # Casos de prueba de los cubrimientos ponderados -/

namespace CFS.Graph
open Finset

private def copies (n : ℕ) (Q : Finset Unit) : ℕ := if () ∈ Q then n else 0

private theorem unit_cover (n : ℕ) : Covers (⊥ : SimpleGraph Unit) (fun _ => n) (copies n) := by
  constructor
  · intro Q _
    exact SimpleGraph.IsClique.of_subsingleton (fun _ _ _ _ => Subsingleton.elim _ _)
  · intro u
    cases u
    have h := single_le_sum (f := fun Q => copies n Q * indicator Q ())
      (fun _ _ => Nat.zero_le _) (mem_univ ({()} : Finset Unit))
    simpa [copies, indicator] using h

private theorem unit_cost (n : ℕ) : cost (copies n) = n := by
  unfold cost
  rw [Fintype.sum_eq_single ({()} : Finset Unit)]
  · simp [copies]
  · intro Q hQ
    have h : () ∉ Q := by
      intro h
      exact hQ (by ext x; cases x; simp [h])
    simp [copies, h]

example : IsPerfect (⊥ : SimpleGraph Unit) := by
  intro U
  refine ⟨copies (indicator U ()), U, ?_, ?_, Subset.rfl, ?_, ?_⟩
  · have h : indicator U = fun _ => indicator U () := by ext x; cases x; rfl
    rw [h]
    exact unit_cover _
  · intro Q hQ x _
    cases x
    by_contra h
    simp [copies, indicator, h] at hQ
  · intro x _ y _ h
    exact (h (Subsingleton.elim _ _)).elim
  · rw [unit_cost]
    by_cases h : () ∈ U
    · have he : U = {()} := by ext x; cases x; simp [h]
      simp [he, indicator]
    · have he : U = ∅ := by ext x; cases x; simp [h]
      simp [he, indicator]

example : Covers (⊥ : SimpleGraph Unit) (fun _ => 10) (copies 10) ∧
    cost (copies 10) = 10 ∧ distinct (copies 10) = 1 := by
  refine ⟨unit_cover _, unit_cost _, ?_⟩
  decide

example : Covers (⊥ : SimpleGraph Empty) 0 0 ∧ cost (V := Empty) 0 = 0 ∧
    distinct (V := Empty) 0 = 0 := by
  refine ⟨⟨by simp, fun v => v.elim⟩, ?_, ?_⟩ <;> simp [cost, distinct]

end CFS.Graph
