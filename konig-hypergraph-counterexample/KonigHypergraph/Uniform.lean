/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigHypergraph.Counterexample

/-!
# Filling the hyperedges up to three vertices

As in Lemma 11 of the article of Hollom and Randall Shaw, hyperedges receive new vertices of their
own until they have three. This preserves the hypothesis of Conjecture 6.3 and the failure of the
Kőnig property.
-/

@[expose] public section

namespace GollinHeuer

section Uniform

variable {β : Type}

/-- The set `E` with `3 - |E|` new vertices that belong only to `E`. -/
noncomputable def fill (E : Set β) : Set (β ⊕ Set β × ℕ) :=
  Sum.inl '' E ∪ (fun t => Sum.inr (E, t)) '' Set.Iio (3 - E.ncard)

/-- The hypergraph `H` with all its hyperedges filled. -/
noncomputable def filled (H : Hypergraph β) : Hypergraph (β ⊕ Set β × ℕ) := sub (fill '' H.edgeSet)

@[simp] theorem inl_mem_fill {E : Set β} {x : β} : Sum.inl x ∈ fill E ↔ x ∈ E := by simp [fill]

theorem inr_mem_fill {E E' : Set β} {t : ℕ} (h : Sum.inr (E', t) ∈ fill E) : E' = E := by
  simp only [fill, Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false, false_or,
    Sum.inr.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, h, _⟩ := h
  exact h.symm

theorem fill_injective : Function.Injective (fill (β := β)) := fun E E' h => by
  ext x; rw [← inl_mem_fill (E := E), h, inl_mem_fill]

theorem fill_ncard {E : Set β} (hE : E.Finite) (h3 : E.ncard ≤ 3) :
    (fill E).Finite ∧ (fill E).ncard = 3 := by
  have f1 : (Sum.inl '' E : Set (β ⊕ Set β × ℕ)).Finite := hE.image _
  have f2 : ((fun t => Sum.inr (E, t)) '' Set.Iio (3 - E.ncard) : Set (β ⊕ Set β × ℕ)).Finite :=
    (Set.finite_Iio _).image _
  refine ⟨f1.union f2, ?_⟩
  rw [fill, Set.ncard_union_eq _ f1 f2, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ (fun a b h => by simpa using h), Set.ncard_Iio_nat]
  · omega
  · rw [Set.disjoint_left]; rintro _ ⟨x, -, rfl⟩ ⟨t, -, h⟩; cases h

theorem fill_disjoint {E E' : Set β} (hne : E ≠ E') :
    Disjoint (fill E) (fill E') ↔ Disjoint E E' := by
  simp only [Set.disjoint_left]
  constructor
  · intro h x hx hx'
    exact h (inl_mem_fill.mpr hx) (inl_mem_fill.mpr hx')
  · rintro h (x | ⟨E'', t⟩) hx hx'
    · exact h (inl_mem_fill.mp hx) (inl_mem_fill.mp hx')
    · exact hne ((inr_mem_fill hx).symm.trans (inr_mem_fill hx'))

/-- If a family of hyperedges has the Kőnig property, so does the filled family. -/
theorem konig_fill {F : Set (Set β)} (h : Konig (sub F)) : Konig (sub (fill '' F)) := by
  obtain ⟨M, A, ⟨hMF, hdis⟩, ⟨-, hcov⟩, hAM, hone⟩ := h
  have hAM' : (Sum.inl '' A : Set (β ⊕ Set β × ℕ)) ⊆ ⋃₀ (fill '' M) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨E, hE, hxE⟩ := hAM hx
    exact ⟨_, ⟨E, hE, rfl⟩, inl_mem_fill.mpr hxE⟩
  refine ⟨fill '' M, Sum.inl '' A, ⟨Set.image_mono hMF, ?_⟩,
    ⟨hAM'.trans (Set.sUnion_subset_sUnion (Set.image_mono hMF)), ?_⟩, hAM', ?_⟩
  · rintro _ ⟨E, hE, rfl⟩ _ ⟨E', hE', rfl⟩ hne
    have hne' : E ≠ E' := fun h => hne (h ▸ rfl)
    exact (fill_disjoint hne').mpr (hdis hE hE' hne')
  · rintro _ ⟨E, hE, rfl⟩
    obtain ⟨x, hx, hxA⟩ := hcov E hE
    exact ⟨_, inl_mem_fill.mpr hx, x, hxA, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    have : fill E ∩ Sum.inl '' A = Sum.inl '' (E ∩ A) := by
      ext x; constructor
      · rintro ⟨hx, y, hy, rfl⟩; exact ⟨y, ⟨inl_mem_fill.mp hx, hy⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩; exact ⟨inl_mem_fill.mpr hy, y, hyA, rfl⟩
    rw [this, Sum.inl_injective.encard_image]
    exact hone E hE

theorem filled_premise {H : Hypergraph β} (h : Premise63 H) : Premise63 (filled H) := by
  intro F hF hfin
  obtain ⟨F₀, hF₀, rfl⟩ := Set.subset_image_iff.mp hF
  have hfin₀ : F₀.Finite := Set.Finite.of_finite_image hfin fill_injective.injOn
  obtain ⟨F', hF', hF'fin, hsub, hK⟩ := h F₀ hF₀ hfin₀
  refine ⟨fill '' F', Set.image_mono hF', hF'fin.image _, Set.image_mono hsub, ?_⟩
  exact (konig_withEdges_iff_sub (filled H) _ (Set.image_mono hF')).mpr
    (konig_fill ((konig_withEdges_iff_sub H F' hF').mp hK))

/-- An optimal pair of `filled H` gives one of `H`: each new vertex in the cover is replaced by an
original vertex of its hyperedge. -/
theorem konig_of_filled [Nonempty β] {H : Hypergraph β} (hne : ∀ E ∈ H.edgeSet, E.Nonempty)
    (h : Konig (filled H)) : Konig H := by
  obtain ⟨M, A, ⟨hMF, hdis⟩, ⟨-, hcov⟩, hAM, hone⟩ := h
  choose! c hc using hne
  let N : Set (Set β) := {E | fill E ∈ M}
  have hN : ∀ E ∈ N, E ∈ H.edgeSet := by
    intro E hE
    obtain ⟨E', hE', h⟩ := hMF hE
    rwa [← fill_injective h]
  -- The vertex of `fill E` in the cover is a new one.
  let P : Set β → Prop := fun E => ∃ t, Sum.inr (E, t) ∈ A ∧ Sum.inr (E, t) ∈ fill E
  let A' : Set β := {x | Sum.inl x ∈ A} ∪ {x | ∃ E ∈ N, P E ∧ x = c E}
  have hPN : ∀ E, P E → E ∈ N := by
    rintro E ⟨t, htA, -⟩
    obtain ⟨E', hE', hx⟩ := hAM htA
    obtain ⟨E'', -, rfl⟩ := hMF hE'
    rw [inr_mem_fill hx]; exact hE'
  have hNdis : ∀ E ∈ N, ∀ E' ∈ N, ∀ x ∈ E, x ∈ E' → E = E' := by
    intro E hE E' hE' x hx hx'
    by_contra hne
    exact Set.disjoint_left.mp ((fill_disjoint hne).mp
      (hdis hE hE' fun h => hne (fill_injective h))) hx hx'
  have hA'N : A' ⊆ ⋃₀ N := by
    rintro x (hx | ⟨E, hE, -, rfl⟩)
    · obtain ⟨E', hE', hxE⟩ := hAM hx
      obtain ⟨E, -, rfl⟩ := hMF hE'
      exact ⟨E, hE', inl_mem_fill.mp hxE⟩
    · exact ⟨E, hE, hc E (hN E hE)⟩
  refine ⟨N, A', ⟨hN, fun E hE E' hE' hne => ?_⟩, ⟨?_, ?_⟩, hA'N, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hx' => hne (hNdis E hE E' hE' x hx hx')
  · exact hA'N.trans (Set.sUnion_subset fun E hE => H.subset_vertexSet_of_mem_edgeSet' (hN E hE))
  · intro E hE
    obtain ⟨x | ⟨E', t⟩, hx, hxA⟩ := hcov _ ⟨E, hE, rfl⟩
    · exact ⟨x, inl_mem_fill.mp hx, Or.inl hxA⟩
    · obtain rfl := inr_mem_fill hx
      have hP : P E' := ⟨t, hxA, hx⟩
      exact ⟨c E', hc E' hE, Or.inr ⟨E', hPN E' hP, hP, rfl⟩⟩
  · intro E hE
    obtain ⟨z, hz⟩ := Set.encard_eq_one.mp (hone _ hE)
    have hzmem : z ∈ fill E ∩ A := hz ▸ rfl
    have huniq : ∀ y ∈ fill E, y ∈ A → y = z := fun y hy hyA => by
      have : y ∈ fill E ∩ A := ⟨hy, hyA⟩
      rw [hz] at this; exact this
    rw [Set.encard_eq_one]
    rcases z with x | ⟨E', t⟩
    · refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨inl_mem_fill.mp hzmem.1, Or.inl hzmem.2⟩, ?_⟩⟩
      rintro y ⟨hy, hyA | ⟨E'', hE'', ⟨t, htA, htE⟩, rfl⟩⟩
      · simpa using huniq _ (inl_mem_fill.mpr hy) hyA
      · obtain rfl := hNdis E hE E'' hE'' _ hy (hc _ (hN _ hE''))
        have := huniq _ htE htA
        cases this
    · obtain rfl := inr_mem_fill hzmem.1
      refine ⟨c E', Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨hc _ (hN _ hE), Or.inr ⟨E', hE, ⟨t, hzmem.2, hzmem.1⟩, rfl⟩⟩, ?_⟩⟩
      rintro y ⟨hy, hyA | ⟨E'', hE'', -, rfl⟩⟩
      · have := huniq _ (inl_mem_fill.mpr hy) hyA
        cases this
      · rw [hNdis E' hE E'' hE'' _ hy (hc _ (hN _ hE''))]

end Uniform

end GollinHeuer
