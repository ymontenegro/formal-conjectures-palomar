/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.SpecialMoments

@[expose] public section

/-!
# Sums of numbers of edges

Upper bounds for sums over disjoint families.
-/

namespace CsokaLippner
open Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B C D A' B' : Set V} {d : ℕ}

lemma ed_le_add (h : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → (a ∈ C ∧ b ∈ D) ∨ (a ∈ A' ∧ b ∈ B')) :
    ed G A B ≤ ed G C D + ed G A' B' := by
  unfold ed
  refine (Finset.card_le_card (fun e he => ?_)).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
  rcases h _ he.1 _ he.2.1 he.2.2 with h1 | h1
  · exact Or.inl ⟨h1.1, h1.2, he.2.2⟩
  · exact Or.inr ⟨h1.1, h1.2, he.2.2⟩

lemma ncard_sum (A : Set V) : A.ncard = ∑ a, if a ∈ A then 1 else 0 := by
  rw [← ncard_filter, Finset.card_filter]

lemma ed_sum (A B : Set V) : ed G A B = ∑ a, if a ∈ A then ed G {a} B else 0 := by
  rw [ed_eq_sum, Finset.sum_filter]

lemma ed_sum_family (I : Set V) (F : V → Set V) (hF : ∀ x ∈ I, F x ⊆ B)
    (hdis : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (F x) (F y)) :
    ∑ x, (if x ∈ I then ed G (F x) C else 0) ≤ ed G B C := by
  rw [← Finset.sum_filter]
  refine sum_ed_le _ F ?_ ?_
  · intro x hx y hy; exact hdis x (by simpa using hx) y (by simpa using hy)
  · intro x hx; exact hF x (by simpa using hx)

lemma ncard_sum_family (I : Set V) (F : V → Set V) (hF : ∀ x ∈ I, F x ⊆ B)
    (hdis : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (F x) (F y)) :
    ∑ x, (if x ∈ I then (F x).ncard else 0) ≤ B.ncard := by
  rw [← Finset.sum_filter, ← ncard_filter (A := B)]
  simp only [← ncard_filter]
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨x, hx, hv⟩ := hv
    exact hF x hx hv
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.1 (hdis x hx y hy hxy) h1 h2

end CsokaLippner
