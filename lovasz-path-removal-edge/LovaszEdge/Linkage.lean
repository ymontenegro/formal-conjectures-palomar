/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Ports

/-! # From distinct to repeated terminals

The hypothesis of the reduction uses the path condition in
[ThomasWollan.IsKLinked](https://github.com/jtraverso/thomas-wollan-linkage/blob/30e3c67717427618e541b2e698dddf6d37aec2ab/ThomasWollan/Spec.lean),
by Juan Pablo Traverso Gianini (Apache-2.0). The order bound follows separately
from the connectivity hypothesis.
-/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

universe u

variable {V : Type u} {G : SimpleGraph V} {r : ℕ}

def DistinctLink (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s t : Fin r → V, Function.Injective s → Function.Injective t → (∀ i j, s i ≠ t j) →
    ∃ p : ∀ i, G.Walk (s i) (t i), (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support

/-- Different paths may meet only at a vertex that is an endpoint of both.
No path may use a terminal internally. -/
def Routes (G : SimpleGraph V) (s t : Fin r → V) : Prop :=
  ∃ p : ∀ i, G.Walk (s i) (t i), (∀ i, (p i).IsPath) ∧
    (∀ i, s i = t i → (p i).Nil) ∧
    (∀ i j, ∀ x ∈ (p i).support, x = s j ∨ x = t j → x = s i ∨ x = t i) ∧
    ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support →
      (x = s i ∨ x = t i) ∧ (x = s j ∨ x = t j)

theorem empty_routes (s t : Fin 0 → V) : Routes G s t :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- The reserved set may contain vertices that are not requested by any pair.
Every edge meets the complement of that set. -/
def ReservedRoutes (G : SimpleGraph V) (s t : Fin r → V) (T : Finset V) : Prop :=
  ∃ p : ∀ i, G.Walk (s i) (t i), (∀ i, (p i).IsPath) ∧
    (∀ i, s i = t i → (p i).Nil) ∧
    (∀ i, ∀ v ∈ (p i).support, v ∈ T → v = s i ∨ v = t i) ∧
    (∀ i, ∀ u v, s(u,v) ∈ (p i).edgeSet → u ∉ T ∨ v ∉ T) ∧
    ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support →
      (x = s i ∨ x = t i) ∧ (x = s j ∨ x = t j)

theorem extend_pair {T : Finset V} {s t : V} (hs : s ∈ T) (ht : t ∈ T)
    {a b : ↥((T : Set V)ᶜ)} (ha : G.Adj s a.val) (hb : G.Adj t b.val)
    {p : (G.induce (T : Set V)ᶜ).Walk a b} (hp : p.IsPath) :
    ∃ q : G.Walk s t, q.IsPath ∧
      (∀ v ∈ q.support, v = s ∨ v = t ∨ ∃ w ∈ p.support, w.val = v) ∧
      ∀ u v, s(u,v) ∈ q.edgeSet → u ∉ T ∨ v ∉ T := by
  by_cases he : s = t
  · subst t
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp⟩
  let f : (G.induce (T : Set V)ᶜ) →g G := ⟨Subtype.val, fun h => h⟩
  let w : G.Walk a.val b.val := p.map f
  have hw : w.IsPath := by
    rw [Walk.isPath_def, show w.support = p.support.map Subtype.val from Walk.support_map _ _]
    exact hp.support_nodup.map Subtype.val_injective
  have hmem (v : V) (hv : v ∈ w.support) : ∃ z ∈ p.support, z.val = v := by
    rw [show w.support = p.support.map Subtype.val from Walk.support_map _ _] at hv
    exact List.mem_map.mp hv
  have havoid {v : V} (hv : v ∈ T) : v ∉ w.support := by
    intro he
    obtain ⟨z, _, rfl⟩ := hmem v he
    exact z.property hv
  refine ⟨Walk.cons ha (w.concat hb.symm), ?_, ?_, ?_⟩
  · rw [Walk.cons_isPath_iff, Walk.isPath_concat, Walk.support_concat]
    exact ⟨⟨hw, havoid ht⟩, by simp [havoid hs, he]⟩
  · intro v hv
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_singleton] at hv
    exact hv.imp_right fun h => h.symm.imp_right (hmem v)
  · intro u v huv
    rw [Walk.mem_edgeSet, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
      List.mem_cons, List.mem_append, List.mem_singleton] at huv
    rcases huv with h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact .inr a.property
      · exact .inl a.property
    · exact .inl (fun hu => havoid hu (edge_ends (P := w) h).1)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact .inl b.property
      · exact .inr b.property

theorem reserved_of_distinct [Fintype V] {m : ℕ}
    (link : ∀ {W : Type u} [Fintype W] {H : SimpleGraph W},
      H.IsKConnected (16 * r) → DistinctLink H r)
    (hg : G.IsKConnected m) (s t : Fin r → V) (T : Finset V)
    (hst : ∀ i, s i ∈ T ∧ t i ∈ T) (hm : 16 * r + T.card ≤ m) :
    ReservedRoutes G s t T := by
  obtain ⟨a, b, hc, ha, hb, hab, he⟩ := ports s t T hg hm
  obtain ⟨p, hp, hdis⟩ := link hc a b ha hb hab
  choose q hq hsub hedge using fun i =>
    extend_pair (hst i).1 (hst i).2 (he i).1 (he i).2 (hp i)
  have hT (i) {v : V} (hv : v ∈ (q i).support) (ht : v ∈ T) : v = s i ∨ v = t i := by
    rcases hsub i v hv with h | h | ⟨z, _, rfl⟩
    · exact .inl h
    · exact .inr h
    · exact (z.property ht).elim
  refine ⟨q, hq, fun i e => (hq i).nil_iff_eq.mpr e, fun i _ => hT i, hedge, ?_⟩
  intro i j hij v hi hj
  by_cases ht : v ∈ T
  · exact ⟨hT i hi ht, hT j hj ht⟩
  have hmem (l) (hl : v ∈ (q l).support) : ∃ z ∈ (p l).support, z.val = v := by
    rcases hsub l v hl with h | h | h
    · exact (ht (h ▸ (hst l).1)).elim
    · exact (ht (h ▸ (hst l).2)).elim
    · exact h
  obtain ⟨z, hz, hzv⟩ := hmem i hi
  obtain ⟨w, hw, hwv⟩ := hmem j hj
  have heq : w = z := Subtype.ext (hwv.trans hzv.symm)
  exact (hdis i j hij z hz (heq ▸ hw)).elim

theorem repeated_of_distinct [Fintype V]
    (link : ∀ {W : Type u} [Fintype W] {H : SimpleGraph W},
      H.IsKConnected (16 * r) → DistinctLink H r)
    (hg : G.IsKConnected (18 * r)) (s t : Fin r → V) : Routes G s t := by
  by_cases hr : r = 0
  · subst r
    exact empty_routes s t
  let T := Finset.univ.image (Sum.elim s t)
  have ht : T.card ≤ 2 * r := by
    have h : T.card ≤ Fintype.card (Fin r ⊕ Fin r) :=
      Finset.card_image_le.trans (by simp)
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hst (i) : s i ∈ T ∧ t i ∈ T :=
    ⟨Finset.mem_image.mpr ⟨.inl i, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨.inr i, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨p, hp, hn, hT, _, hdis⟩ := reserved_of_distinct link hg s t T hst (by omega)
  refine ⟨p, hp, hn, ?_, hdis⟩
  intro i j v hv he
  apply hT i v hv
  rcases he with rfl | rfl
  · exact (hst j).1
  · exact (hst j).2

end LovaszPathRemoval.Edge
