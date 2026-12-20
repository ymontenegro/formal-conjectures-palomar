/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Detour
public import LovaszEdge.Bridge

/-! # Choosing the three contacts and protecting the other routes -/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y : V} {P Q : G.Walk x y}
variable {D C F E : Set V} {k m r : ℕ} {T : Finset V}

/-- Pick a contact that is neither the first nor the last visit to the available set.
The reserved set E may be smaller than R, since the connector can meet the boundary. -/
theorem middle_contact {R : Set V} (he : E ⊆ R)
    (fresh : ∀ {U Z : Set V}, U ⊆ D → Z ⊆ Dᶜ → U.ncard ≤ 2 → Z.ncard ≤ 2 →
      ∃ a b, Contact P D T F R a b ∧ a ∉ U ∧ b ∉ Z)
    (hf : F ⊆ D) :
    ∃ i j b b', Visits P (F \ E) i j ∧ Contact P D T F R b b' ∧
      b ≠ P.getVert i ∧ b ≠ P.getVert j := by
  obtain ⟨a, a', c, c', e, e', ha, hc, hE, hca, _, hea, hec, _, _⟩ :=
    three_of_fresh hf fresh
  obtain ⟨i, j, hv⟩ := extreme_visits (D := F \ E) (edge_ends ha.2.2.2.2).1
    ⟨ha.1, fun h => ha.2.1 (he h)⟩
  refine ⟨i, j, ?_⟩
  by_cases h1 : a ≠ P.getVert i ∧ a ≠ P.getVert j
  · exact ⟨a, a', hv, ha, h1⟩
  by_cases h2 : c ≠ P.getVert i ∧ c ≠ P.getVert j
  · exact ⟨c, c', hv, hc, h2⟩
  exact ⟨e, e', hv, hE, by grind⟩

/-- The ambient graph for the internal boundary of F is the induced graph on D. -/
theorem inside_boundary {A : Set D}
    {a b : V} (ha : a ∈ Subtype.val '' A)
    (hn : a ∉ Subtype.val '' boundary (G.induce D) A)
    (hb : b ∈ D) (he : G.Adj a b) : b ∈ Subtype.val '' A := by
  obtain ⟨v, hv, rfl⟩ := ha
  refine ⟨⟨b, hb⟩, ?_, rfl⟩
  by_contra hm
  exact hn ⟨v, ⟨hv, ⟨b, hb⟩, hm, he⟩, rfl⟩

theorem contacts_on_side [Fintype V] (hg : G.IsKConnected (threshold k))
    (hd : D ⊆ (T : Set V)ᶜ) (ht : T.card < k) (hout : 2 * k < Dᶜ.ncard)
    (hc : ∀ v ∈ D, ∀ w, (G.deleteEdges P.edgeSet).Adj v w → w ∈ D ∨ w ∈ T)
    {A : Set D} (ha : 4 * (width k) ^ 2 < A.ncard)
    (hb : (boundary (G.induce D) A).ncard ≤ 2 * (width k) ^ 2)
    (he : E ⊆ D) (hec : E.ncard ≤ T.card + 2 * (k * T.card)) :
    ∃ i j b b', Visits P ((Subtype.val '' A) \ E) i j ∧
      Contact P D T (Subtype.val '' A) (Subtype.val '' boundary (G.induce D) A ∪ E) b b' ∧
      b ≠ P.getVert i ∧ b ≠ P.getVert j := by
  let B := Subtype.val '' boundary (G.induce D) A
  let F := Subtype.val '' A
  have hf : F ⊆ D := by rintro _ ⟨u, _, rfl⟩; exact u.property
  have hr : B ∪ E ⊆ D := by
    apply Set.union_subset _ he
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  have hr' : (B ∪ E).ncard ≤ 2 * (width k) ^ 2 + T.card + 2 * (k * T.card) := by
    have hn : B.ncard ≤ 2 * (width k) ^ 2 := by
      unfold B
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hb
    exact (Set.ncard_union_le _ _).trans (by omega)
  have hfn : F.ncard = A.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  obtain ⟨h1, h2, h3⟩ := room_contact ht (le_refl (width k))
  apply middle_contact Set.subset_union_right _ hf
  exact fun hu hz huc hzc =>
    fresh_contact hg hd hc hf hr
      (fun _ hv hn _ hw ha => inside_boundary hv (fun h => hn (.inl h)) hw ha)
      (by omega) (by omega)
      (by unfold threshold; omega) hu hz huc hzc

theorem room_reserved (hm : m < k) (hr : r ≤ m ^ 2 + k * m + m + 2)
    (ht : T.card ≤ m + 2 * (k * m) + 4) :
    16 * r + T.card ≤ width k := by
  have h1 := requests hm hr
  have h2 : k * m ≤ k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left k hm.le
  have h3 := square_le (k := k) (by omega)
  have h4 : k * m + k ≤ k ^ 2 := by
    have h := Nat.mul_le_mul_left k (show m + 1 ≤ k from hm)
    rw [Nat.mul_add, Nat.mul_one] at h
    rwa [pow_two]
  unfold width
  omega

/-- A link inside F survives the new deletion if each of its edges has an
endpoint outside the reserved set and off the connector. -/
theorem link_survives (h : Detour P Q C D)
    {u v : V} (p : G.Walk u v) (hfree : ∀ a ∈ p.support, a ∉ T → a ∈ D ∧ a ∉ C)
    (he : ∀ a b, s(a,b) ∈ p.edgeSet → a ∉ T ∨ b ∉ T) :
    ∀ a b, s(a,b) ∈ p.edgeSet → (G.deleteEdges Q.edgeSet).Adj a b := by
  intro a b hab
  obtain ⟨ha, hb⟩ := edge_ends hab
  exact h.restored ((he a b hab).imp (hfree a ha) (hfree b hb))
    ((SimpleGraph.mem_edgeSet G).mp (p.edgeSet_subset_edgeSet hab))

end LovaszPathRemoval.Edge
