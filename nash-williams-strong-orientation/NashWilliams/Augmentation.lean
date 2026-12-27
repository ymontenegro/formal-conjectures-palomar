/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.PairingGraph
public import NashWilliams.Balanced
public import Mathlib.Data.Fintype.Sum

/-!
# From an optimal pairing to the orientation

Add one edge for each pair. The resulting graph has even degrees. Take a balanced orientation of it
and remove the added edges.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[expose] public section

namespace NashWilliams
open Finset
variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P] [DecidableEq V]

def Graph.addEdges (G : Graph V E) (Q : Graph V P) : Graph V (E ⊕ P) :=
  ⟨Sum.elim G.left Q.left, Sum.elim G.right Q.right⟩

theorem cut_addEdges_card (G : Graph V E) (Q : Graph V P) (S : Finset V) :
    (cut (G.addEdges Q) S).card = (cut G S).card + (cut Q S).card := by
  simp only [cut_card_eq_sum, Fintype.sum_sum_type, Graph.addEdges, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem degree_addEdges (G : Graph V E) (Q : Graph V P) (v : V) :
    degree (G.addEdges Q) v = degree G v + degree Q v := by
  simp only [degree_eq_sum, Fintype.sum_sum_type, Graph.addEdges, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem outCut_card_eq_sum (G : Graph V E) (o : E → Bool) (S : Finset V) :
    (outCut G o S).card = ∑ e : E,
      if (if o e then G.left e ∈ S ∧ G.right e ∉ S else G.right e ∈ S ∧ G.left e ∉ S)
        then 1 else 0 :=
  (sum_boole _ univ).symm

theorem outCut_addEdges_card (G : Graph V E) (Q : Graph V P) (o : E ⊕ P → Bool)
    (S : Finset V) : (outCut (G.addEdges Q) o S).card =
      (outCut G (fun e => o (.inl e)) S).card + (outCut Q (fun e => o (.inr e)) S).card := by
  simp only [outCut_card_eq_sum, Fintype.sum_sum_type, Graph.addEdges, Sum.elim_inl,
    Sum.elim_inr]
  rfl

theorem outCut_subset_cut (G : Graph V E) (o : E → Bool) (S : Finset V) :
    outCut G o S ⊆ cut G S := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have h := (mem_filter.mp he).2
  cases ho : o e <;> simp only [ho, Bool.false_eq_true, ite_false, ite_true] at h <;> tauto

theorem le_directedConnectivity (G : Graph V E) (o : E → Bool) {x y : V} (hxy : x ≠ y) {k : ℕ}
    (h : ∀ S : Finset V, x ∈ S → y ∉ S → k ≤ (outCut G o S).card) :
    k ≤ directedConnectivity G o x y := by
  simp only [directedConnectivity, if_neg hxy]
  apply le_csInf
  · exact ⟨(outCut G o {x}).card, {x}, by simp, by simpa using hxy.symm, rfl⟩
  · rintro n ⟨S, hx, hy, rfl⟩
    exact h S hx hy

/-- Adding an edge for each pair of odd vertices makes all degrees even. -/
theorem even_degree_augmentation (G : Graph V E) {p : V → V} (hp : IsOddPairing G p) (v : V) :
    Even (degree (G.addEdges (pairingGraph p)) v) := by
  rw [degree_addEdges, pairingGraph_degree p hp.1]
  by_cases h : p v = v
  · rw [if_pos h, add_zero]
    exact (hp.2 v).mp h
  · rw [if_neg h]
    exact (Nat.not_even_iff_odd.mp fun he => h ((hp.2 v).mpr he)).add_one

/-- Theorem 1 from Theorem 2: an optimal pairing gives a well-balanced orientation. -/
theorem exists_wellBalanced_of_optimalPairing (G : Graph V E) {p : V → V}
    (hp : IsOptimalPairing G p) : ∃ o : E → Bool, WellBalanced G o := by
  obtain ⟨o, ho⟩ := exists_balanced_orientation _ (even_degree_augmentation G hp.1)
  refine ⟨fun e => o (.inl e), fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y; simp [localConnectivity]
  · apply le_directedConnectivity G _ hxy
    intro S hx hy
    have h1 := ho S
    have h2 := hp.2 S x hx y hy
    have h3 := card_le_card (outCut_subset_cut (pairingGraph p) (fun e => o (.inr e)) S)
    rw [outCut_addEdges_card, cut_addEdges_card] at h1
    rw [pairingGraph_cut_card p hp.1.1] at h1 h3
    omega

end NashWilliams
