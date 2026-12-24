/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import StiebitzPartition.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Partitions into `k` parts

Induction on `k`: split off one part with the theorem for two parts and continue with the rest.
-/

@[expose] public section

namespace Stiebitz

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The theorem for two parts inside a set of vertices `S`. -/
lemma split_on {S : Finset V} (hS : S.Nonempty) (a b : V → ℕ)
    (h : ∀ v ∈ S, a v + b v + 1 ≤ dg G S v) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      Good G a A ∧ Good G b B := by
  classical
  let e : S ↪ V := Function.Embedding.subtype _
  have key : ∀ (X : Finset S) (v : S), dg (G.comap e) X v = dg G (X.map e) v := by
    intro X v
    rw [dg, dg, ← card_map e]
    congr 1
    ext w
    simp only [mem_map, mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, x, h2, rfl⟩
    · rintro ⟨h1, x, h2, rfl⟩
      exact ⟨x, ⟨h1, h2⟩, rfl⟩
  have huniv : (univ : Finset S).map e = S := by
    ext w
    simp [e]
  have : Nonempty S := hS.to_subtype
  obtain ⟨A, hA, hB, h1, h2⟩ := partition (G.comap e) (fun v => a v) (fun v => b v) fun v => by
    rw [← dg_univ, key, huniv]
    exact h v v.2
  refine ⟨A.map e, Aᶜ.map e, hA.map, hB.map, (disjoint_map e).2 disjoint_compl_right, ?_, ?_, ?_⟩
  · rw [← map_union, union_compl, huniv]
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
    exact (h1 v hv).trans_eq (key A v)
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
    exact (h2 v hv).trans_eq (key Aᶜ v)

/-- A partition of `S` into `k + 1` parts, by induction on `k`. -/
lemma parts_on (k : ℕ) : ∀ (f : Fin (k + 1) → V → ℕ) {S : Finset V}, S.Nonempty →
    (∀ v ∈ S, (∑ i, f i v) + k ≤ dg G S v) →
    ∃ P : Fin (k + 1) → Finset V, (∀ i, (P i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ univ.biUnion P = S ∧ ∀ i, Good G (f i) (P i) := by
  induction k with
  | zero =>
    intro f S hS h
    refine ⟨fun _ => S, fun _ => hS, fun i j hij => (hij (by omega)).elim,
      by ext; simp, fun i v hv => ?_⟩
    have := h v hv
    obtain rfl : i = 0 := by omega
    simpa using this
  | succ k ih =>
    intro f S hS h
    obtain ⟨A, B, hA, hB, hAB, hU, hgA, hgB⟩ := split_on (G := G) hS (f 0)
      (fun v => (∑ i : Fin (k + 1), f i.succ v) + k) fun v hv => by
        have := h v hv
        rw [Fin.sum_univ_succ] at this
        omega
    obtain ⟨P, hP, hdis, hPU, hg⟩ := ih (fun i => f i.succ) hB hgB
    have hPB : ∀ i, P i ⊆ B := fun i => hPU ▸ subset_biUnion_of_mem P (mem_univ i)
    refine ⟨Fin.cons A P, Fin.cases hA hP, ?_, ?_, Fin.cases hgA hg⟩
    · refine Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ => ?_)
        fun i => Fin.cases (fun _ => ?_) fun j hij => ?_
      · exact disjoint_of_subset_right (hPB j) hAB
      · exact (disjoint_of_subset_right (hPB i) hAB).symm
      · exact hdis i j fun h => hij (h ▸ rfl)
    · rw [← hU, ← hPU]
      ext v
      simp [Fin.exists_fin_succ]

/-- The theorem for `k ≥ 1` parts. -/
theorem partition_parts {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (f : Fin k → V → ℕ)
    (h : ∀ v, (∑ i, f i v) + (k - 1) ≤ G.degree v) :
    ∃ P : Fin k → Finset V, (∀ i, (P i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Finset.univ ∧
      ∀ i, ∀ v ∈ P i, f i v ≤ (G.neighborFinset v ∩ P i).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact parts_on k f Finset.univ_nonempty fun v _ => by
    rw [dg_univ]
    exact h v

end Stiebitz
