/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CloudsContinuum.Lines
public import CloudsContinuum.Choice

/-!
# From the continuum to clouds (Komjáth)

A space with at most `ℵ_n` points is covered by clouds around any `n + 2` distinct noncollinear
points.
-/

@[expose] public section

open Cardinal Set Module

namespace Clouds.Proofs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_clouds_of_le_aleph (n : ℕ) (hE : #E ≤ ℵ_ n) (a : Fin (n + 2) → E) (ha : Function.Injective a)
    (hcol : ¬ Collinear ℝ (range a)) :
    ∃ C : Fin (n + 2) → Set E, (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ := by
  classical
  -- `B` is the union of the lines through two centers.
  let B : Set E := {x | ∃ i j, i ≠ j ∧ x ∈ line[ℝ, a i, a j]}
  have hB : ∀ k, a k ∈ B := by
    intro k
    obtain ⟨j, hj⟩ := exists_ne k
    exact ⟨k, j, hj.symm, left_mem_affineSpan_pair ℝ _ _⟩
  have hne : ∀ k, ∀ x : {x // x ∉ B}, a k ≠ x.1 := fun k x h => x.2 (h ▸ hB k)
  let r : Fin (n + 2) × E → AffineSubspace ℝ E := fun p => line[ℝ, a p.1, p.2]
  let e : {x // x ∉ B} → Finset (range r) :=
    fun x => Finset.univ.image fun k => ⟨r (k, x.1), mem_range_self _⟩
  have hinj : ∀ x : {x // x ∉ B}, Function.Injective
      fun k => (⟨r (k, x.1), mem_range_self _⟩ : range r) := by
    intro x i j hij
    by_contra hne'
    have h : line[ℝ, a i, x.1] = line[ℝ, a j, x.1] := congrArg Subtype.val hij
    have hj : a j ∈ line[ℝ, a i, x.1] := h ▸ left_mem_affineSpan_pair ℝ _ _
    have := eq_line (finrank_line (hne i x)) (left_mem_affineSpan_pair ℝ _ _) hj
      (fun h => hne' (ha h))
    exact x.2 ⟨i, j, hne', this ▸ right_mem_affineSpan_pair ℝ _ _⟩
  have he : ∀ x, ∀ l ∈ e x, x.1 ∈ l.1 ∧ finrank ℝ l.1.direction = 1 := by
    intro x l hl
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
    exact ⟨right_mem_affineSpan_pair ℝ _ _, finrank_line (hne k x)⟩
  have hcard : #(range r) ≤ ℵ_ n := by
    refine mk_range_le.trans ?_
    rw [mk_prod, lift_id, lift_id, ← mul_eq_self (aleph0_le_aleph (n : Ordinal))]
    exact mul_le_mul' ((mk_lt_aleph0 (α := Fin (n + 2))).le.trans (aleph0_le_aleph _)) hE
  obtain ⟨g, hg, hfin⟩ := exists_finite_to_one_choice n e
    (fun x => by rw [Finset.card_image_of_injective _ (hinj x)]; simp)
    (by
      intro x y hxy p hp q hq hp' hq'
      by_contra hpq
      exact hxy (Subtype.ext (eq_point (he x p hp).2 (he x q hq).2
        (fun h => hpq (Subtype.ext h)) (he x p hp).1 (he y p hp').1 (he x q hq).1 (he y q hq').1)))
    hcard
  refine ⟨fun k => {x | ∃ h : x ∉ B, (g ⟨x, h⟩).1 = line[ℝ, a k, x]} ∪
    ⋃ p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2 ∧ a k ∉ line[ℝ, a p.1, a p.2]},
      (line[ℝ, a p.1.1, a p.1.2] : Set E), ?_, ?_⟩
  · intro k L hk hL
    rw [inter_union_distrib_left, inter_iUnion]
    refine Set.Finite.union ?_ (Set.finite_iUnion fun p => Set.Subsingleton.finite ?_)
    · rcases eq_empty_or_nonempty ((L : Set E) ∩
        {x | ∃ h : x ∉ B, (g ⟨x, h⟩).1 = line[ℝ, a k, x]}) with h0 | ⟨x₀, hx₀, hx₀B, hx₀g⟩
      · rw [h0]; exact finite_empty
      · have aux : ∀ x ∈ L, ∀ h : x ∉ B, line[ℝ, a k, x] = L :=
          fun x hx h => eq_line hL hk hx (hne k ⟨x, h⟩)
        refine ((hfin (g ⟨x₀, hx₀B⟩)).image Subtype.val).subset ?_
        rintro x ⟨hx, hxB, hxg⟩
        refine ⟨⟨x, hxB⟩, Subtype.ext ?_, rfl⟩
        rw [hxg, hx₀g, aux x hx hxB, aux x₀ hx₀ hx₀B]
    · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩
      exact eq_point hL (finrank_line fun h => p.2.1 (ha h))
        (fun h => p.2.2 (h ▸ hk)) h1 h3 h2 h4
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ B
    · obtain ⟨i, j, hij, hxl⟩ := hx
      obtain ⟨k, hk⟩ : ∃ k, a k ∉ line[ℝ, a i, a j] := by
        by_contra hcon
        push Not at hcon
        have h : Collinear ℝ (line[ℝ, a i, a j] : Set E) := by
          rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
            direction_affineSpan]
          exact collinear_pair ℝ _ _
        exact hcol (h.subset (range_subset_iff.2 hcon))
      exact ⟨k, Or.inr (mem_iUnion.2 ⟨⟨(i, j), hij, hk⟩, hxl⟩)⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hg ⟨x, hx⟩)
      exact ⟨k, Or.inl ⟨hx, (congrArg Subtype.val hk).symm⟩⟩

end Clouds.Proofs
