/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThomasWollan.Spec

/-!
# Counting edges: `ρ(Y)`

`Ed G Y` is the finset of edges with an end in `Y`, so `rho G Y = (Ed G Y).card`; `nb G v` is the
neighbourhood of `v`. The main counting fact is `sum_deg_le_two_rho`:
`Σ_{y ∈ Y} deg y + Σ_{x ∈ W − Y} |N(x) ∩ Y| ≤ 2 ρ(Y)` (double counting of ordered adjacent pairs).
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical

/-- The edges of `G` with at least one end in `Y`. -/
noncomputable def Ed (G : SimpleGraph V) (Y : Finset V) : Finset (Sym2 V) :=
  univ.filter (fun e => e ∈ G.edgeSet ∧ ∃ y ∈ Y, y ∈ e)

/-- The neighbourhood of `v` as a finset. -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

@[simp] theorem mem_nb {G : SimpleGraph V} {v w : V} : w ∈ nb G v ↔ G.Adj v w := by
  simp [nb]

theorem mem_Ed {G : SimpleGraph V} {Y : Finset V} {e : Sym2 V} :
    e ∈ Ed G Y ↔ e ∈ G.edgeSet ∧ ∃ y ∈ Y, y ∈ e := by
  simp [Ed]

theorem mk_mem_Ed {G : SimpleGraph V} {Y : Finset V} {u v : V} :
    s(u, v) ∈ Ed G Y ↔ G.Adj u v ∧ (u ∈ Y ∨ v ∈ Y) := by
  rw [mem_Ed, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨h, y, hy, hye⟩
    rcases Sym2.mem_iff.1 hye with rfl | rfl
    · exact ⟨h, Or.inl hy⟩
    · exact ⟨h, Or.inr hy⟩
  · rintro ⟨h, hu | hv⟩
    · exact ⟨h, u, hu, Sym2.mem_mk_left _ _⟩
    · exact ⟨h, v, hv, Sym2.mem_mk_right _ _⟩

theorem rho_eq (G : SimpleGraph V) (Y : Finset V) : rho G Y = (Ed G Y).card := by
  unfold rho
  congr 1
  ext e
  simp [Ed]

theorem rho_le_of_subset {G H : SimpleGraph V} {Y Z : Finset V}
    (h : ∀ u v, G.Adj u v → (u ∈ Y ∨ v ∈ Y) → H.Adj u v ∧ (u ∈ Z ∨ v ∈ Z)) :
    rho G Y ≤ rho H Z := by
  rw [rho_eq, rho_eq]
  apply card_le_card
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_Ed] at he ⊢
    exact h u v he.1 he.2

theorem rho_congr {G H : SimpleGraph V} {Y : Finset V}
    (h : ∀ u v, u ∈ Y → (G.Adj u v ↔ H.Adj u v)) : rho G Y = rho H Y := by
  apply le_antisymm
  · apply rho_le_of_subset
    intro u v huv hY
    rcases hY with hu | hv
    · exact ⟨(h u v hu).1 huv, Or.inl hu⟩
    · exact ⟨((h v u hv).1 huv.symm).symm, Or.inr hv⟩
  · apply rho_le_of_subset
    intro u v huv hY
    rcases hY with hu | hv
    · exact ⟨(h u v hu).2 huv, Or.inl hu⟩
    · exact ⟨((h v u hv).2 huv.symm).symm, Or.inr hv⟩

theorem rho_mono {G H : SimpleGraph V} {Y Z : Finset V} (hGH : G ≤ H) (hYZ : Y ⊆ Z) :
    rho G Y ≤ rho H Z :=
  rho_le_of_subset fun _ _ huv hY =>
    ⟨hGH huv, hY.imp (fun h => hYZ h) (fun h => hYZ h)⟩

@[simp] theorem rho_empty (G : SimpleGraph V) : rho G ∅ = 0 := by
  rw [rho_eq]
  simp [Ed]

theorem exists_adj_of_rho_pos {G : SimpleGraph V} {Y : Finset V} (h : 0 < rho G Y) :
    ∃ u ∈ Y, ∃ v, G.Adj u v := by
  rw [rho_eq] at h
  obtain ⟨e, he⟩ := Finset.card_pos.1 h
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_Ed] at he
    rcases he.2 with hu | hv
    · exact ⟨u, hu, v, he.1⟩
    · exact ⟨v, hv, u, he.1.symm⟩

/-- Deleting an edge with an end in `Y` decreases `ρ(Y)` by one. -/
theorem rho_deleteEdge {G : SimpleGraph V} {Y : Finset V} {u v : V} (huv : G.Adj u v)
    (hu : u ∈ Y ∨ v ∈ Y) : rho (G.deleteEdges {s(u, v)}) Y + 1 = rho G Y := by
  rw [rho_eq, rho_eq]
  have : Ed (G.deleteEdges {s(u, v)}) Y = (Ed G Y).erase s(u, v) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_erase, mk_mem_Ed, mk_mem_Ed, SimpleGraph.deleteEdges_adj]
      simp only [Set.mem_singleton_iff]
      tauto
  rw [this, card_erase_add_one (mk_mem_Ed.2 ⟨huv, hu⟩)]

/-- Double counting of ordered adjacent pairs:
`Σ_{y ∈ Y} deg y + Σ_{x ∈ W − Y} |N(x) ∩ Y| ≤ 2 ρ(Y)`. -/
theorem sum_deg_le_two_rho (G : SimpleGraph V) (Y W : Finset V) :
    ∑ y ∈ Y, (nb G y).card + ∑ x ∈ W \ Y, (nb G x ∩ Y).card ≤ 2 * rho G Y := by
  set D : Finset (V × V) :=
    (univ ×ˢ univ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ Y ∨ p.2 ∈ Y)) with hD
  have h1 : ∑ y ∈ Y, (nb G y).card = (Y.biUnion fun y => (nb G y).image (fun w => (y, w))).card := by
    rw [card_biUnion]
    · refine sum_congr rfl fun y _ => ?_
      rw [card_image_of_injective _ (fun a b h => by simpa using h)]
    · intro a _ b _ hab
      try dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [mem_image] at hp hp'
      obtain ⟨w, -, rfl⟩ := hp
      obtain ⟨w', -, h⟩ := hp'
      exact hab (congrArg Prod.fst h).symm
  have h2 : ∑ x ∈ W \ Y, (nb G x ∩ Y).card =
      ((W \ Y).biUnion fun x => (nb G x ∩ Y).image (fun w => (x, w))).card := by
    rw [card_biUnion]
    · refine sum_congr rfl fun y _ => ?_
      rw [card_image_of_injective _ (fun a b h => by simpa using h)]
    · intro a _ b _ hab
      try dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [mem_image] at hp hp'
      obtain ⟨w, -, rfl⟩ := hp
      obtain ⟨w', -, h⟩ := hp'
      exact hab (congrArg Prod.fst h).symm
  have hdisj : Disjoint (Y.biUnion fun y => (nb G y).image (fun w => (y, w)))
      ((W \ Y).biUnion fun x => (nb G x ∩ Y).image (fun w => (x, w))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [mem_biUnion, mem_image] at hp hp'
    obtain ⟨y, hy, w, -, rfl⟩ := hp
    obtain ⟨x, hx, w', -, h⟩ := hp'
    have := congrArg Prod.fst h
    simp at this
    subst this
    exact (mem_sdiff.1 hx).2 hy
  have hsub : (Y.biUnion fun y => (nb G y).image (fun w => (y, w))) ∪
      ((W \ Y).biUnion fun x => (nb G x ∩ Y).image (fun w => (x, w))) ⊆ D := by
    intro p hp
    simp only [mem_union, mem_biUnion, mem_image, mem_inter, mem_nb] at hp
    rw [hD, mem_filter]
    rcases hp with ⟨y, hy, w, hw, rfl⟩ | ⟨x, hx, w, ⟨hw, hwY⟩, rfl⟩
    · exact ⟨by simp, hw, Or.inl hy⟩
    · exact ⟨by simp, hw, Or.inr hwY⟩
  have hD2 : D.card ≤ 2 * rho G Y := by
    rw [rho_eq]
    have himg : D.image (fun p => s(p.1, p.2)) ⊆ Ed G Y := by
      intro e he
      rw [mem_image] at he
      obtain ⟨p, hp, rfl⟩ := he
      rw [hD, mem_filter] at hp
      exact mk_mem_Ed.2 hp.2
    calc D.card ≤ 2 * (D.image (fun p => s(p.1, p.2))).card := by
          apply card_le_mul_card_image
          intro e he
          rw [mem_image] at he
          obtain ⟨p, -, rfl⟩ := he
          calc (D.filter (fun q => s(q.1, q.2) = s(p.1, p.2))).card
              ≤ ({(p.1, p.2), (p.2, p.1)} : Finset (V × V)).card := by
                apply card_le_card
                intro q hq
                rw [mem_filter, Sym2.eq_iff] at hq
                rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · simp [← h1, ← h2]
                · simp [← h1, ← h2]
            _ ≤ 2 := card_le_two
      _ ≤ 2 * (Ed G Y).card := Nat.mul_le_mul_left _ (card_le_card himg)
  rw [h1, h2, ← card_union_of_disjoint hdisj]
  exact (card_le_card hsub).trans hD2

end ThomasWollan
