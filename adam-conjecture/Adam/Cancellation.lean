/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Basic

/-!
# Cancel the cycles unaffected by a reversal

A cycle through a specified arc is a permutation taking the tail to the head.
All other cycles contribute the same term on both sides of a reversal.
-/

@[expose] public section

namespace AdamConjecture

open Equiv

variable {V : Type*}

/-- The permutations counted by `numDirectedCycles`. -/
def cycles (G : Digraph V) : Set (Perm V) :=
  {σ | σ.IsCycle ∧ ∀ x, σ x ≠ x → G.Adj x (σ x)}

/-- Cycles using the arc from `u` to `v`, for distinct vertices `u` and `v`. -/
def through (G : Digraph V) (u v : V) : Set (Perm V) :=
  {σ | σ ∈ cycles G ∧ σ u = v}

/-- Cycles whose successor and predecessor at `v` are prescribed. -/
def anchored (G : Digraph V) (v s t : V) : Set (Perm V) :=
  {σ | σ ∈ cycles G ∧ σ v = s ∧ σ t = v}

variable {G : Digraph V} {u v : V}

theorem cycles_split [Fintype V] (G : Digraph V) (u v : V) :
    numDirectedCycles G = {σ ∈ cycles G | σ u ≠ v}.ncard + (through G u v).ncard := by
  have h : Disjoint {σ ∈ cycles G | σ u ≠ v} (through G u v) :=
    Set.disjoint_left.mpr fun _ ha hb => ha.2 hb.2
  rw [← Set.ncard_union_eq h]
  change (cycles G).ncard = _
  congr 1
  ext σ
  by_cases hs : σ u = v <;> simp [through, hs]

theorem unaffected (hne : u ≠ v) (hvu : ¬ G.Adj v u) :
    {σ ∈ cycles G | σ u ≠ v} = {σ ∈ cycles (reverseArc G u v) | σ v ≠ u} := by
  ext σ
  constructor
  · rintro ⟨⟨hc, h⟩, huv⟩
    refine ⟨⟨hc, fun x hx => Or.inl ⟨h x hx, ?_⟩⟩, ?_⟩
    · rintro ⟨rfl, he⟩
      exact huv he
    · intro he
      exact hvu (he ▸ h v (by rw [he]; exact hne))
  · rintro ⟨⟨hc, h⟩, hσ⟩
    refine ⟨⟨hc, fun x hx => ?_⟩, ?_⟩
    · rcases h x hx with ⟨ha, _⟩ | ⟨rfl, he⟩
      · exact ha
      · exact (hσ he).elim
    · intro he
      rcases h u (by rw [he]; exact hne.symm) with ⟨_, hnot⟩ | ⟨he', _⟩
      · exact hnot ⟨rfl, he⟩
      · exact hne he'

theorem reverse_count_iff [Fintype V] (hne : u ≠ v) (hvu : ¬ G.Adj v u) :
    numDirectedCycles G < numDirectedCycles (reverseArc G u v) ↔
      (through G u v).ncard < (through (reverseArc G u v) v u).ncard := by
  rw [cycles_split G u v, cycles_split (reverseArc G u v) v u,
    unaffected hne hvu, Nat.add_lt_add_iff_left]

end AdamConjecture
