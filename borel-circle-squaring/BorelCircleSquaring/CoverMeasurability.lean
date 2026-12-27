/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.CoverGeometry

/-!
# Measurability of the cover

Used in Theorem 5.5. The property preserved is that, for each `g`, the set of `x` with
`g +ᵥ x ∈ S x` is measurable. The seed has it and an absorption step preserves it, and it yields
the measurability of the fibres of any function of the finite pattern.
-/

@[expose] public noncomputable section

open Set MeasureTheory
namespace MarksUnger.CoverAux

variable {d : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]

/-- Membership in `S x`, in the coordinates of `x`, is measurable. -/
def FibMeasurable (d : ℕ) {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]
    (S : X → Set X) : Prop :=
  ∀ g : Fin d → ℤ, MeasurableSet {x | g +ᵥ x ∈ S x}

/-- The seed: the ball of radius `r` around `x`. -/
theorem fibMeasurable_ball (hl : IsFree d X) (r : ℕ) :
    FibMeasurable d fun x : X => Ball (d := d) r {x} := by
  intro g
  have : {x : X | g +ᵥ x ∈ Ball (d := d) r {x}} = {_x | Near r g} := by
    ext x
    constructor
    · rintro ⟨y, rfl, k, hk, e⟩
      have h0 : (-g + k) +ᵥ y = y := by rw [← vadd_vadd, e, vadd_vadd]; simp
      have h1 := hl _ _ h0
      rw [neg_add_eq_zero] at h1
      exact h1 ▸ hk
    · exact fun h => ⟨x, rfl, g, h, rfl⟩
  rw [this]
  exact .const _

/-- **Absorption step.** `b` certifies that the region `R c` is near `S x`, and `u` that the point
lies in the collar of `R c`. -/
theorem fibMeasurable_absorb (hact : MeasurableAction d X) (r : ℕ) {C : Set X}
    (hC : MeasurableSet C)
    {S R : X → Set X} (hS : FibMeasurable d S) (hR : FibMeasurable d R)
    (hRo : ∀ c, ∀ y ∈ R c, ∃ g : Fin d → ℤ, g +ᵥ c = y) :
    FibMeasurable d fun x => Absorb (d := d) r (S x) {Q | ∃ c ∈ C, Q = R c} := by
  intro g
  have : {x | g +ᵥ x ∈ Absorb (d := d) r (S x) {Q | ∃ c ∈ C, Q = R c}} =
      {x | g +ᵥ x ∈ S x} ∪ ⋃ (h : Fin d → ℤ) (a : Fin d → ℤ) (b : Fin d → ℤ) (u : Fin d → ℤ)
        (_ : Near r (h + b - a) ∧ Near r (g - h - u)),
        {x | a +ᵥ x ∈ S x} ∩ (fun x => h +ᵥ x) ⁻¹'
          (C ∩ {c | b +ᵥ c ∈ R c} ∩ {c | u +ᵥ c ∈ R c}) := by
    ext x
    simp only [Absorb, mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
      exists_prop]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, ⟨a', ha', b', hb', k, hk, hkb⟩, z, hz, m, hm, hmz⟩
      obtain ⟨b, rfl⟩ := hRo c b' hb'
      obtain ⟨u, rfl⟩ := hRo c z hz
      have hcx : (-(m + u) + g) +ᵥ x = c := by
        rw [← vadd_vadd, ← hmz, vadd_vadd, vadd_vadd]; simp
      have hax : (-k + b + (-(m + u) + g)) +ᵥ x = a' := by
        rw [← vadd_vadd, hcx, ← vadd_vadd, ← hkb, vadd_vadd]; simp
      refine ⟨-(m + u) + g, -k + b + (-(m + u) + g), b, u, ⟨?_, ?_⟩, ?_, ?_⟩
      · convert hk using 1; abel
      · convert hm using 1; abel
      · rwa [hax]
      · rw [hcx]; exact ⟨⟨hc, hb'⟩, hz⟩
    · rintro ⟨h, a, b, u, ⟨h1, h2⟩, ha, ⟨hc, hb⟩, hu⟩
      refine ⟨_, ⟨h +ᵥ x, hc, rfl⟩, ⟨_, ha, _, hb, h + b - a, h1, ?_⟩, _, hu, g - h - u, h2, ?_⟩
      · rw [vadd_vadd, vadd_vadd]; congr 1; abel
      · rw [vadd_vadd, vadd_vadd]; congr 1; abel
  rw [this]
  exact (hS g).union (.iUnion fun h => .iUnion fun a => .iUnion fun b => .iUnion fun u =>
    .iUnion fun _ => (hS a).inter (hact h ((hC.inter (hR b)).inter (hR u))))

omit [AddAction (Fin d → ℤ) X] in
/-- Fibres of a finite pattern with measurable membership. -/
theorem fiber_pattern {P : X → Finset (Fin d → ℤ)} (hP : ∀ g, MeasurableSet {x | g ∈ P x})
    (S : Finset (Fin d → ℤ)) : MeasurableSet {x | P x = S} := by
  have : {x | P x = S} = ⋂ g : Fin d → ℤ, {x | g ∈ P x ↔ g ∈ S} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff]
  rw [this]
  refine .iInter fun g => ?_
  by_cases h : g ∈ S
  · simpa only [h, iff_true] using hP g
  · simp only [h, iff_false]; exact (hP g).compl

omit [AddAction (Fin d → ℤ) X] in
/-- Fibres of any function of the pattern, for example `filling`. -/
theorem fiber_function {β : Type*} {P : X → Finset (Fin d → ℤ)}
    (hP : ∀ g, MeasurableSet {x | g ∈ P x}) (H : Finset (Fin d → ℤ) → β) (S : β) :
    MeasurableSet {x | H (P x) = S} := by
  have : {x | H (P x) = S} = ⋃ (Q : Finset (Fin d → ℤ)) (_ : H Q = S), {x | P x = Q} := by
    ext x; simp
  rw [this]
  exact .iUnion fun Q => .iUnion fun _ => fiber_pattern hP Q

end MarksUnger.CoverAux
