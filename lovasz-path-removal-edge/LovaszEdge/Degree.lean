/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Core
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! # Degree bounds after deleting the edges of a path -/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y : V} {P : G.Walk x y}

theorem edge_ends {u v : V} (h : s(u, v) ∈ P.edgeSet) :
    u ∈ P.support ∧ v ∈ P.support := by
  rw [← Walk.edgeSet_toSubgraph, Subgraph.mem_edgeSet] at h
  exact ⟨P.mem_verts_toSubgraph.mp h.fst_mem, P.mem_verts_toSubgraph.mp h.snd_mem⟩

/-- The bound uses simplicity alone. The graph induced on the path may have chords. -/
theorem lost_edges (hp : P.IsPath) (v : V) :
    ∃ S : Finset V, S.card ≤ 2 ∧ ∀ w, s(v, w) ∈ P.edgeSet → w ∈ S := by
  by_cases hv : v ∈ P.support
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    refine ⟨{P.getVert (i - 1), P.getVert (i + 1)},
      (Finset.card_insert_le _ _).trans (by simp), fun w hw => ?_⟩
    rw [← Walk.edgeSet_toSubgraph, Subgraph.mem_edgeSet] at hw
    obtain ⟨j, hj, hjl⟩ := (Walk.toSubgraph_adj_iff P).mp hw
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he := getVert_inj hp (by omega) hi h1
      exact .inr (by rw [← he, h2])
    · have he := getVert_inj hp (by omega) hi h2
      exact .inl (by rw [show i - 1 = j by omega, h1])
  · exact ⟨∅, by simp, fun _ hw => False.elim (hv (edge_ends hw).1)⟩

variable [Fintype V] {m q : ℕ}

theorem min_degree (hg : G.IsKConnected m) (v : V) : m ≤ (G.neighborSet v).ncard := by
  rw [Set.ncard_eq_toFinset_card']
  exact le_card_of_nbrs hg (v := v) (by simp) (fun w hw => Set.mem_toFinset.mpr hw)

theorem degree_loss (hg : G.IsKConnected m) (hp : P.IsPath) (v : V) :
    m ≤ ((G.deleteEdges P.edgeSet).neighborSet v).ncard + 2 := by
  obtain ⟨S, hc, hs⟩ := lost_edges hp v
  have h : G.neighborSet v ⊆ (G.deleteEdges P.edgeSet).neighborSet v ∪ (S : Set V) := by
    intro w hw
    by_cases he : s(v, w) ∈ P.edgeSet
    · exact .inr (hs w he)
    · exact .inl (deleteEdges_adj.mpr ⟨hw, he⟩)
  have he := (min_degree hg v).trans ((Set.ncard_le_ncard h).trans (Set.ncard_union_le _ _))
  rw [Set.ncard_coe_finset] at he
  omega

/-- A closed side of a cut loses at most the cut size in additional degree. -/
theorem side_degree {D : Set V} {T : Finset V}
    (hc : ∀ v ∈ D, ∀ w, G.Adj v w → w ∈ D ∨ w ∈ T) (v : D) :
    (G.neighborSet v.val).ncard ≤ ((G.induce D).neighborSet v).ncard + T.card := by
  let S := (G.induce D).neighborSet v
  have h : G.neighborSet v.val ⊆ Subtype.val '' S ∪ (T : Set V) := by
    intro w hw
    rcases hc _ v.property w hw with hd | ht
    · exact .inl ⟨⟨w, hd⟩, hw, rfl⟩
    · exact .inr ht
  have he := (Set.ncard_le_ncard h).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective] at he
  exact he

theorem initial_core (hg : G.IsKConnected m) (hp : P.IsPath)
    (hq : 0 < q) (hm : 6 * q ^ 2 + 2 ≤ m) :
    ∃ A : Set V, 4 * q ^ 2 < A.ncard ∧
      ((G.deleteEdges P.edgeSet).induce A).IsKConnected q := by
  have : Nonempty V := ⟨x⟩
  have hd (v : V) : 6 * q ^ 2 ≤ ((G.deleteEdges P.edgeSet).neighborSet v).ncard := by
    have := degree_loss hg hp v
    omega
  obtain ⟨A, ha, _, hc⟩ := small_boundary_core hq hd
  exact ⟨A, ha, hc⟩

theorem side_core (hg : G.IsKConnected m) (hp : P.IsPath)
    {D : Set V} {T : Finset V} (hd : D.Nonempty)
    (hc : ∀ v ∈ D, ∀ w, (G.deleteEdges P.edgeSet).Adj v w → w ∈ D ∨ w ∈ T)
    (hq : 0 < q) (hm : 6 * q ^ 2 + T.card + 2 ≤ m) :
    ∃ F : Set D, 4 * q ^ 2 < F.ncard ∧ (boundary (G.induce D) F).ncard ≤ 2 * q ^ 2 ∧
      ((G.induce D).induce F).IsKConnected q := by
  have : Nonempty D := hd.to_subtype
  apply small_boundary_core hq
  intro v
  have h1 := degree_loss hg hp v.val
  have h2 := side_degree hc v
  have h3 : ((G.deleteEdges P.edgeSet).induce D).neighborSet v ⊆
      (G.induce D).neighborSet v := fun _ h => (deleteEdges_adj.mp h).1
  have h4 := Set.ncard_le_ncard h3
  omega

end LovaszPathRemoval.Edge
