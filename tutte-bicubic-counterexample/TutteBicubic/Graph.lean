/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TutteBicubic.Tables

/-! # The Ellingham–Horton graph on 54 vertices: definition, cubic and bipartite -/

@[expose] public section

namespace EllinghamHorton

/-- The 81 edges, with the vertex labels of SageMath (`EllinghamHorton54Graph`). -/
def edges : List (Nat × Nat) := [
  (0, 1), (0, 11), (0, 15), (1, 2), (1, 47), (2, 3), (2, 13), (3, 4), (3, 8), (4, 5), (4, 15),
  (5, 6), (5, 10), (6, 7), (6, 30), (7, 8), (7, 12), (8, 9), (9, 10), (9, 29), (10, 11), (11, 12),
  (12, 13), (13, 14), (14, 15), (14, 48), (16, 17), (16, 21), (16, 28), (17, 24), (17, 29),
  (18, 19), (18, 23), (18, 30), (19, 20), (19, 31), (20, 21), (20, 32), (21, 33), (22, 23),
  (22, 27), (22, 28), (23, 29), (24, 25), (24, 30), (25, 26), (25, 31), (26, 27), (26, 32),
  (27, 33), (28, 31), (32, 52), (33, 53), (34, 35), (34, 39), (34, 46), (35, 42), (35, 47),
  (36, 37), (36, 41), (36, 48), (37, 38), (37, 49), (38, 39), (38, 50), (39, 51), (40, 41),
  (40, 45), (40, 46), (41, 47), (42, 43), (42, 48), (43, 44), (43, 49), (44, 45), (44, 50),
  (45, 51), (46, 49), (50, 52), (51, 53), (52, 53)]

/-- The Ellingham–Horton graph on 54 vertices. -/
def G : SimpleGraph (Fin 54) where
  Adj u v := (u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have H : ∀ e ∈ edges, e.1 ≠ e.2 := by decide +kernel
    rcases h with h | h <;> exact H _ h rfl⟩

/-- Neighbours of `v`, each with the index of its edge. -/
def nbrs (v : Nat) : List (Nat × Nat) := incidence.getD v []

/-- Edge number `i`. -/
def edge (i : Nat) : Nat × Nat := edges.getD i (0, 0)

theorem edges_lt : ∀ e ∈ edges, e.1 < 54 ∧ e.2 < 54 := by decide +kernel

theorem nbrs_spec : ∀ v < 54, ∀ q ∈ nbrs v,
    q.1 < 54 ∧ q.2 < 81 ∧ (edge q.2 = (v, q.1) ∨ edge q.2 = (q.1, v)) := by decide +kernel

theorem edges_nbrs : ∀ e ∈ edges,
    e.2 ∈ (nbrs e.1).map Prod.fst ∧ e.1 ∈ (nbrs e.2).map Prod.fst := by decide +kernel

theorem nbrs_nodup : ∀ v < 54, ((nbrs v).map Prod.fst).Nodup ∧ (nbrs v).length = 3 := by
  decide +kernel

theorem edge_eq {i : Nat} (h : i < edges.length) : edge i = edges[i] := by
  simp [edge, h]

theorem edge_mem {i : Nat} (h : i < 81) : edge i ∈ edges := by
  have hl : edges.length = 81 := by decide +kernel
  rw [edge_eq (by omega)]
  exact List.getElem_mem _

theorem adj_iff (u v : Fin 54) : G.Adj u v ↔ v.1 ∈ (nbrs u.1).map Prod.fst := by
  constructor
  · rintro (h | h)
    · exact (edges_nbrs _ h).1
    · exact (edges_nbrs _ h).2
  · intro h
    obtain ⟨q, hq, hv⟩ := List.mem_map.1 h
    obtain ⟨-, h2, h3⟩ := nbrs_spec u.1 u.2 q hq
    have := edge_mem h2
    rcases h3 with h3 | h3 <;> rw [h3, hv] at this
    · exact Or.inl this
    · exact Or.inr this

/-- The three neighbours of each vertex, with the indices of the edges. -/
theorem neighbors (v : Fin 54) : ∃ (a b c : Fin 54) (i j k : Nat),
    nbrs v.1 = [(a.1, i), (b.1, j), (c.1, k)] ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    G.neighborSet v = {a, b, c} := by
  obtain ⟨hn, hl⟩ := nbrs_nodup v.1 v.2
  have hlt := nbrs_spec v.1 v.2
  match hv : nbrs v.1, hl with
  | [(a, i), (b, j), (c, k)], _ =>
    rw [hv] at hn hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
    obtain ⟨ha, hb, hc⟩ := hlt
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hn
    refine ⟨⟨a, ha.1⟩, ⟨b, hb.1⟩, ⟨c, hc.1⟩, i, j, k, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [Fin.ext_iff] using hn.1.1
    · simpa [Fin.ext_iff] using hn.1.2
    · simpa [Fin.ext_iff] using hn.2.1
    · ext w
      rw [SimpleGraph.mem_neighborSet, adj_iff, hv]
      simp [Fin.ext_iff]

/-- `G` is cubic. -/
theorem cubic (v : Fin 54) : (G.neighborSet v).ncard = 3 := by
  obtain ⟨a, b, c, _, _, _, -, hab, hac, hbc, h⟩ := neighbors v
  rw [h]
  exact Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- `G` is bipartite. -/
theorem bipartite : G.Colorable 2 := by
  have H : ∀ e ∈ edges, colouring.testBit e.1 ≠ colouring.testBit e.2 := by decide +kernel
  have C : G.Coloring Bool := SimpleGraph.Coloring.mk (fun v => colouring.testBit v.1) (by
    rintro u v (h | h)
    · exact H _ h
    · exact (H _ h).symm)
  simpa using C.colorable

end EllinghamHorton
