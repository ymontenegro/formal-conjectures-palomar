module

public import Precios.Bicoloracion
public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import Mathlib.Tactic.TautoSet

/-! Descomposición simultánea de dos pares de bases con iguales multiplicidades. -/

@[expose] public section

namespace Precios

open Set
variable {α : Type*} {A B C D U I : Set α} {M N : Matroid α}

/-- Una biyección entre lados disjuntos da un emparejamiento en su unión. -/
private lemma matching_of_bijOn {f : α → α} (hf : BijOn f A B) (hd : Disjoint A B) :
    ∃ p : Matching (A ∪ B), ∀ x ∈ A, p.mate x = f x := by
  classical
  let g (z : α) := if hz : z ∈ B then (hf.surjOn hz).choose else f z
  have left (x : α) (hx : x ∈ A) : g x = f x := by
    exact dite_eq_right (disjoint_left.mp hd hx)
  have right (x : α) (hx : x ∈ A) : g (f x) = x := by
    have h := hf.surjOn (hf.mapsTo hx)
    simp only [g, dite_eq_left (hf.mapsTo hx)]
    exact hf.injOn h.choose_spec.1 hx h.choose_spec.2
  have pair (x : α) (hx : x ∈ A) : f x ≠ x := by
    intro he
    exact disjoint_left.mp hd hx (he ▸ hf.mapsTo hx)
  have spec (z : α) (hz : z ∈ A ∪ B) : g z ∈ A ∪ B ∧ g (g z) = z ∧ g z ≠ z := by
    rcases hz with ha | hb
    · rw [left z ha]
      exact ⟨Or.inr (hf.mapsTo ha), right z ha, pair z ha⟩
    · obtain ⟨x, hx, rfl⟩ := hf.surjOn hb
      rw [right x hx]
      exact ⟨Or.inl hx, left x hx, (pair x hx).symm⟩
  exact ⟨⟨g, fun z hz => (spec z hz).1, fun z hz => (spec z hz).2.1,
    fun z hz => (spec z hz).2.2⟩, left⟩

/-- Al retirar la intersección fija quedan dos lados disjuntos. -/
private lemma single_bijOn {f : α → α} (hf : BijOn f A B)
    (hfix : ∀ x ∈ A ∩ B, f x = x) : BijOn f (A \ B) (B \ A) := by
  refine ⟨?_, hf.injOn.mono sdiff_subset, ?_⟩
  · intro x hx
    refine ⟨hf.mapsTo hx.1, fun h => ?_⟩
    have he : f x = x := hf.injOn h hx.1 (hfix _ ⟨h, hf.mapsTo hx.1⟩)
    exact hx.2 (he ▸ hf.mapsTo hx.1)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy.1
    exact ⟨x, ⟨hx, fun hb => hy.2 ((hfix x ⟨hx, hb⟩).symm ▸ hx)⟩, rfl⟩

/-- Cada transversal del emparejamiento, junto con las copias dobles, es base.
Se representa el multiconjunto por su soporte U y su conjunto de dobles I. -/
private lemma matching_for_bases (hM : M.IsStronglyBaseOrderable)
    (ha : M.IsBase A) (hb : M.IsBase B) (hu : A ∪ B = U) (hi : A ∩ B = I) :
    ∃ p : Matching (U \ I), ∀ K : Set α,
      (∀ x ∈ U \ I, p.mate x ∈ K ↔ x ∉ K) → M.IsBase (I ∪ (U ∩ K)) := by
  subst U I
  rw [show (A ∪ B) \ (A ∩ B) = (A \ B) ∪ (B \ A) by tauto_set]
  obtain ⟨f, hf, hfix, exch⟩ := hM.exists_bijOn_id_inter ha hb
  have h := single_bijOn hf hfix
  obtain ⟨p, hp⟩ := matching_of_bijOn h (by tauto_set)
  refine ⟨p, ?_⟩
  intro K hK
  have flip (x : α) (hx : x ∈ A \ B) : f x ∈ K ↔ x ∉ K := by
    rw [← hp x hx]
    exact hK _ (Or.inl hx)
  have image : f '' ((A \ B) \ K) = (B \ A) ∩ K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h.mapsTo hx.1, (flip _ hx.1).mpr hx.2⟩
    · rintro ⟨hy, hyK⟩
      obtain ⟨x, hx, rfl⟩ := h.surjOn hy
      exact ⟨x, ⟨hx, (flip _ hx).mp hyK⟩, rfl⟩
  have hbase := exch ((A \ B) \ K) (sdiff_subset.trans sdiff_subset)
  rw [image, show (A \ ((A \ B) \ K)) ∪ ((B \ A) ∩ K) =
    A ∩ B ∪ ((A ∪ B) ∩ K) by
      ext z
      simp only [mem_union, mem_sdiff, mem_inter_iff]
      grind only] at hbase
  exact hbase

/-- Si un multiconjunto es suma de dos bases en cada matroide, también
es suma de dos bases comunes. Las bases pueden coincidir o solaparse. -/
theorem common_decomposition [Fintype α]
    (hM : M.IsStronglyBaseOrderable) (hN : N.IsStronglyBaseOrderable)
    (ha : M.IsBase A) (hb : M.IsBase B) (hc : N.IsBase C) (hd : N.IsBase D)
    (hu : A ∪ B = C ∪ D) (hi : A ∩ B = C ∩ D) :
    ∃ X Y, M.IsBase X ∧ N.IsBase X ∧ M.IsBase Y ∧ N.IsBase Y ∧
      X ∪ Y = A ∪ B ∧ X ∩ Y = A ∩ B := by
  obtain ⟨p, hp⟩ := matching_for_bases hM ha hb rfl rfl
  obtain ⟨q, hq⟩ := matching_for_bases hN hc hd hu.symm hi.symm
  obtain ⟨K, h, g⟩ := p.bicolor q
  refine ⟨_, _, hp K h, hq K g, hp Kᶜ ?_, hq Kᶜ ?_, ?_, ?_⟩
  · exact fun x hx => not_congr (h x hx)
  · exact fun x hx => not_congr (g x hx)
  all_goals
    ext z
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    grind only

end Precios
