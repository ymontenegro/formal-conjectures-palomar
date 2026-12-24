/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import StiebitzPartition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Minimum degrees, and sharpness of the bound
-/

@[expose] public section

namespace Stiebitz

/-- The case of constant functions, in terms of minimum degrees of induced subgraphs. -/
theorem partition_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) (h : s + t + 1 ≤ G.minDegree) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      s ≤ (G.induce (A : Set V)).minDegree ∧
      t ≤ (G.induce ((Aᶜ : Finset V) : Set V)).minDegree := by
  have key : ∀ (X : Finset V) (k : ℕ), X.Nonempty →
      (∀ v ∈ X, k ≤ (G.neighborFinset v ∩ X).card) → k ≤ (G.induce (X : Set V)).minDegree := by
    intro X k hX hk
    have : Nonempty (X : Set V) := hX.to_subtype
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_
    refine (hk v v.2).trans (le_of_eq ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    simp
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [G.minDegree_of_subsingleton] at h
    omega
  obtain ⟨A, hA, hB, h1, h2⟩ := partition G (fun _ => s) (fun _ => t)
    fun v => h.trans (G.minDegree_le_degree v)
  exact ⟨A, hA, hB, key A s hA h1, key Aᶜ t hB h2⟩

/-- The complete graph on `s + t + 1` vertices has degree `s + t` and no partition as above. -/
theorem sharp (s t : ℕ) :
    (∀ v, (⊤ : SimpleGraph (Fin (s + t + 1))).degree v = s + t) ∧
    ¬ ∃ A : Finset (Fin (s + t + 1)), A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, s ≤ ((⊤ : SimpleGraph (Fin (s + t + 1))).neighborFinset v ∩ A).card) ∧
      (∀ v ∈ Aᶜ, t ≤ ((⊤ : SimpleGraph (Fin (s + t + 1))).neighborFinset v ∩ Aᶜ).card) := by
  refine ⟨fun v => by simp, ?_⟩
  rintro ⟨A, ⟨x, hx⟩, ⟨y, hy⟩, h1, h2⟩
  have key : ∀ (X : Finset (Fin (s + t + 1))), ∀ v ∈ X,
      ((⊤ : SimpleGraph (Fin (s + t + 1))).neighborFinset v ∩ X).card < X.card := fun X v hv =>
    Finset.card_lt_card ⟨Finset.inter_subset_right, fun hs => by simpa using hs hv⟩
  have h3 := (h1 x hx).trans_lt (key A x hx)
  have h4 := (h2 y hy).trans_lt (key Aᶜ y hy)
  have h5 := A.card_add_card_compl
  rw [Fintype.card_fin] at h5
  omega

end Stiebitz
