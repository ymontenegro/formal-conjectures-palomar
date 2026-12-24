/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card

/-! # The size condition in 3-connectedness is automatic for cubic graphs

This result is not used by `Solution.lean`. -/

public section

/-- A nonempty finite cubic graph has more than three vertices. -/
theorem three_lt_card_of_cubic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : ∀ v, (G.neighborSet v).ncard = 3) [Nonempty V] : 3 < Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := Set.ncard_insert_of_notMem (G.notMem_neighborSet_self (a := v)) (Set.toFinite _)
  have h2 := Set.ncard_le_ncard (Set.subset_univ (insert v (G.neighborSet v))) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, h1, h v] at h2
  omega
