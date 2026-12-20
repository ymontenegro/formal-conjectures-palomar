/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Assembly

/-! # Using one of the routes as the connector

The map f includes the second core into the original graph. All other routes
survive, including edges that belonged to the old path. The selected crossing
edge is restored and the first core remains intact.
-/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V}
variable {P : G.Walk x y} {D S : Set V} {i j k r : ℕ} {a b : W}

theorem walk_in_image {f : W → V} (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (p : H.Walk a b) (hs : ∀ w ∈ p.support, f w ∈ S) : RIn G S (f a) (f b) := by
  induction p with
  | nil => exact RIn.rfl'
  | @cons u v z huv p ih =>
    have hw : ∀ w ∈ p.support, f w ∈ S := fun w h => hs w (by simp [h])
    exact (RIn.single (hs u (by simp)) (hw v p.start_mem_support) (hf _ _ huv)).trans (ih hw)

theorem routed_detour [Fintype W] (hg : H.IsKConnected k)
    {f : W → V} (hinj : Function.Injective f)
    (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (hs : ∀ w, f w ∉ S) (hi : P.toSubgraph.IsInduced) (hv : Visits P D i j)
    (s t : Fin r → W) (T : Finset W) (hst : ∀ l, s l ∈ T ∧ t l ∈ T)
    (hr : 16 * r + T.card ≤ k) (hd : ∀ w, w ∉ T → f w ∈ D)
    (l : Fin r) (h1 : f (s l) = P.getVert i) (h2 : f (t l) = P.getVert j)
    (hb : b ∈ T) (hb1 : b ≠ s l) (hb2 : b ≠ t l)
    (hbd : f b ∈ D) {b' : V} (he : G.Adj (f b) b') :
    ∃ (Q : G.Walk x y) (C : Set V) (p : ∀ z, H.Walk (s z) (t z)),
      Detour P Q C D ∧ (∀ z, (p z).IsPath) ∧
      (∀ z z', z ≠ z' → ∀ w ∈ (p z).support, w ∈ (p z').support →
        (w = s z ∨ w = t z) ∧ (w = s z' ∨ w = t z')) ∧
      (∀ z, ∀ w ∈ (p z).support, w ∈ T → w = s z ∨ w = t z) ∧
      (G.deleteEdges P.edgeSet).induce S ≤ (G.deleteEdges Q.edgeSet).induce S ∧
      (G.deleteEdges Q.edgeSet).Adj (f b) b' ∧
      (∀ w ∈ T, w ≠ s l → w ≠ t l → f w ∉ C) ∧
      (∀ z, z ≠ l → ∀ u v, s(u,v) ∈ (p z).edgeSet →
        (G.deleteEdges Q.edgeSet).Adj (f u) (f v)) := by
  obtain ⟨p, hp, _, havoid, hedge, hdis⟩ := reserved_routes hg s t T hst hr
  let C := f '' {w | w ∈ (p l).support}
  have hin (w) (hw : w ∈ (p l).support) : f w ∈ C := ⟨w, hw, rfl⟩
  have hs1 : P.getVert i ∈ C := h1 ▸ hin _ (p l).start_mem_support
  have hs2 : P.getVert j ∈ C := h2 ▸ hin _ (p l).end_mem_support
  have hpath := walk_in_image hf (p l) hin
  rw [h1, h2] at hpath
  obtain ⟨Q, hq⟩ := detour hi hv hs1 hs2 hpath
  have hiff (w) (h : f w ∈ C) : w ∈ (p l).support := by
    obtain ⟨v, hv, he⟩ := h
    exact hinj he ▸ hv
  have hprot (w) (hw : w ∈ T) (hw1 : w ≠ s l) (hw2 : w ≠ t l) : f w ∉ C :=
    fun h => (havoid l w (hiff w h) hw).elim hw1 hw2
  have hsc : Disjoint S C := by
    apply Set.disjoint_left.mpr
    rintro _ hu ⟨w, _, rfl⟩
    exact hs w hu
  refine ⟨Q, C, p, hq, hp, hdis, havoid, hq.core hsc,
    hq.restored (.inl ⟨hbd, hprot b hb hb1 hb2⟩) he, hprot, ?_⟩
  intro z hzl u v huv
  have hfree (w) (hw : w ∈ (p z).support) (ht : w ∉ T) : f w ∈ D ∧ f w ∉ C := by
    refine ⟨hd w ht, fun h => ht ?_⟩
    rcases (hdis z l hzl w hw (hiff w h)).1 with rfl | rfl
    · exact (hst z).1
    · exact (hst z).2
  obtain ⟨hu, hv⟩ := edge_ends huv
  exact hq.restored ((hedge z u v huv).imp (hfree _ hu) (hfree _ hv))
    (hf _ _ ((SimpleGraph.mem_edgeSet H).mp ((p z).edgeSet_subset_edgeSet huv)))

end LovaszPathRemoval.Edge
