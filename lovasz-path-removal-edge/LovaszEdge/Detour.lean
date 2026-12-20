/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Contacts

/-! # Shortening a detour while controlling the deleted edges

We use the interval argument of the vertex version for k = 2. Here we must
also protect edges of the links inside the second core. The interval runs
from the first to the last visit to a specified set of available vertices.
-/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y : V} {P Q : G.Walk x y}
variable {C D S : Set V} {i j : ℕ}

theorem along (P : G.Walk x y) (hij : i ≤ j) (hj : j ≤ P.length)
    (hs : ∀ t, i ≤ t → t ≤ j → P.getVert t ∈ S) :
    RIn G S (P.getVert i) (P.getVert j) := by
  induction j, hij using Nat.le_induction with
  | base => exact RIn.rfl'
  | succ k hk ih =>
    exact (ih (by omega) (fun t ht h => hs t ht (by omega))).tail
      (hs k hk (by omega)) (hs _ (by omega) (by omega)) (P.adj_getVert_succ (by omega))

def Visits (P : G.Walk x y) (D : Set V) (i j : ℕ) : Prop :=
  i ≤ j ∧ j ≤ P.length ∧ P.getVert i ∈ D ∧ P.getVert j ∈ D ∧
    ∀ t ≤ P.length, P.getVert t ∈ D → i ≤ t ∧ t ≤ j

theorem extreme_visits {u : V} (hu : u ∈ P.support) (hd : u ∈ D) :
    ∃ i j, Visits P D i j := by
  let I := (Finset.range (P.length + 1)).filter fun n => P.getVert n ∈ D
  have hm (n : ℕ) : n ∈ I ↔ n ≤ P.length ∧ P.getVert n ∈ D := by simp [I]
  obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  have hI : I.Nonempty := ⟨n, (hm n).mpr ⟨hn, hd⟩⟩
  have hi := I.min'_mem hI
  have hj := I.max'_mem hI
  refine ⟨I.min' hI, I.max' hI, I.min'_le _ hj, ((hm _).mp hj).1,
    ((hm _).mp hi).2, ((hm _).mp hj).2, fun t ht h => ?_⟩
  have he := (hm t).mpr ⟨ht, h⟩
  exact ⟨I.min'_le _ he, I.le_max' _ he⟩

/-- Every new edge touches the connector. All vertices of D outside the connector
are absent from the new path, even after shortening it by arbitrary chords. -/
def Detour (P Q : G.Walk x y) (C D : Set V) : Prop :=
  Q.IsPath ∧ Q.toSubgraph.IsInduced ∧ (∀ v ∈ D, v ∉ C → v ∉ Q.support) ∧
    ∀ u v, s(u,v) ∈ Q.edgeSet → u ∈ C ∨ v ∈ C ∨ s(u,v) ∈ P.edgeSet

theorem detour (hi : P.toSubgraph.IsInduced) (hv : Visits P D i j)
    (hc : P.getVert i ∈ C) (hc' : P.getVert j ∈ C)
    (hr : RIn G C (P.getVert i) (P.getVert j)) :
    ∃ Q : G.Walk x y, Detour P Q C D := by
  obtain ⟨hij, hj, _, _, hvisit⟩ := hv
  let U := C ∪ {v | v ∈ P.support ∧ v ∉ D}
  have mem (t : ℕ) (ht : t ≤ P.length) (he : t ≤ i ∨ j ≤ t) : P.getVert t ∈ U := by
    by_cases hd : P.getVert t ∈ D
    · obtain ⟨hl, hu⟩ := hvisit t ht hd
      rcases (show t = i ∨ t = j by omega) with rfl | rfl
      · exact .inl hc
      · exact .inl hc'
    · exact .inr ⟨P.getVert_mem_support t, hd⟩
  have first : RIn G U x (P.getVert i) := by
    simpa using along (S := U) P (Nat.zero_le i) (by omega)
      (fun t _ ht => mem t (by omega) (.inl ht))
  have last : RIn G U (P.getVert j) y := by
    simpa using along (S := U) P hj le_rfl (fun t ht he => mem t he (.inr ht))
  have hx : x ∈ U := by simpa using mem 0 (by omega) (.inl (Nat.zero_le _))
  have hw := first.trans ((hr.mono (show C ⊆ U from Set.subset_union_left)).trans last)
  obtain ⟨Q, hQ, hI, hs⟩ := exists_induced_path hx hw
  refine ⟨Q, hQ, hI, fun v hd hnc hq => ((hs v hq).resolve_left hnc).2 hd, ?_⟩
  intro u v he
  obtain ⟨hu, hv⟩ := edge_ends he
  by_cases huc : u ∈ C
  · exact .inl huc
  by_cases hvc : v ∈ C
  · exact .inr (.inl hvc)
  right; right
  rw [← Walk.edgeSet_toSubgraph, Subgraph.mem_edgeSet]
  exact hi (P.mem_verts_toSubgraph.mpr ((hs u hu).resolve_left huc).1)
    (P.mem_verts_toSubgraph.mpr ((hs v hv).resolve_left hvc).1)
    ((SimpleGraph.mem_edgeSet G).mp (Q.edgeSet_subset_edgeSet he))

theorem Detour.kept (h : Detour P Q C D) {u v : V} (hu : u ∉ C) (hv : v ∉ C)
    (he : (G.deleteEdges P.edgeSet).Adj u v) : (G.deleteEdges Q.edgeSet).Adj u v := by
  obtain ⟨hg, hp⟩ := deleteEdges_adj.mp he
  exact deleteEdges_adj.mpr ⟨hg, fun e =>
    hp (((h.2.2.2 _ _ e).resolve_left hu).resolve_left hv)⟩

theorem Detour.restored (h : Detour P Q C D) {u v : V}
    (hu : u ∈ D ∧ u ∉ C ∨ v ∈ D ∧ v ∉ C) (he : G.Adj u v) :
    (G.deleteEdges Q.edgeSet).Adj u v := by
  refine deleteEdges_adj.mpr ⟨he, fun e => ?_⟩
  exact hu.elim (fun ha => h.2.2.1 _ ha.1 ha.2 (edge_ends e).1)
    (fun ha => h.2.2.1 _ ha.1 ha.2 (edge_ends e).2)

theorem Detour.core (h : Detour P Q C D) (hs : Disjoint S C) :
    (G.deleteEdges P.edgeSet).induce S ≤ (G.deleteEdges Q.edgeSet).induce S := by
  intro a b he
  exact h.kept (Set.disjoint_left.mp hs a.property) (Set.disjoint_left.mp hs b.property) he

end LovaszPathRemoval.Edge
