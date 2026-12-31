/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Assembly
public import GaboriauLyons.GreenFunction
public import GaboriauLyons.FreeAction
public import GaboriauLyons.Labels

@[expose] public section

/-!
# The theorem

The two forms of the Gaboriau–Lyons theorem.
-/

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace GaboriauLyons

attribute [local instance] shiftAct

/-- Ergodicity with respect to invariant sets implies ergodicity with respect to the sets that are
invariant up to null sets. -/
theorem IsFreeErgodicAction.ergodic_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : FreeGroup (Fin 2) →* Equiv.Perm X} (h : IsFreeErgodicAction μ a) {s : Set X}
    (hs : MeasurableSet s) (hinv : ∀ g, a g ⁻¹' s =ᵐ[μ] s) : μ s = 0 ∨ μ sᶜ = 0 := by
  have : Countable (FreeGroup (Fin 2)) :=
    Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
  let t : Set X := ⋂ g, a g ⁻¹' s
  have ht : MeasurableSet t := MeasurableSet.iInter fun g => (h.mp g).measurable hs
  have hts : t =ᵐ[μ] s := by
    filter_upwards [ae_all_iff.2 fun g => Filter.eventuallyEqSet_iff.1 (hinv g)] with x hx
    exact ⟨fun hxt => (hx 1).1 (mem_iInter.1 hxt 1), fun hxs => mem_iInter.2 fun g => (hx g).2 hxs⟩
  have hti : ∀ g, a g ⁻¹' t = t := fun g => by
    ext x
    simp only [t, mem_preimage, mem_iInter]
    refine ⟨fun hx k => ?_, fun hx k => ?_⟩
    · have := hx (k * g⁻¹)
      rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right] at this
    · rw [← Equiv.Perm.mul_apply, ← map_mul]; exact hx _
  rcases h.ergodic t ht hti with h0 | h0
  · exact Or.inl ((measure_congr hts).symm.trans h0)
  · exact Or.inr ((measure_congr hts.compl).symm.trans h0)

namespace Main

/-- The theorem, with the orbit of almost every point. -/
theorem exists_action (Γ : Type) [Group Γ] [Countable Γ] (hΓ : ¬ Amenable Γ) :
    ∃ a : FreeGroup (Fin 2) →* Equiv.Perm (Γ → I), IsFreeErgodicAction (bernoulliMeasure Γ) a ∧
      ∀ᵐ x ∂(bernoulliMeasure Γ), ∀ g, ∃ h : Γ, a g x = shift h x :=
  exists_action_of_steps greenWeight freeAction labels Γ hΓ

/-- The theorem, in terms of orbits. -/
theorem exists_orbits (Γ : Type) [Group Γ] [Countable Γ] (hΓ : ¬ Amenable Γ) :
    ∃ a : FreeGroup (Fin 2) →* Equiv.Perm (Γ → I),
      (∀ g, MeasurePreserving (a g) (bernoulliMeasure Γ) (bernoulliMeasure Γ)) ∧
      (∀ᵐ x ∂(bernoulliMeasure Γ), ∀ g, a g x = x → g = 1) ∧
      (∀ s, MeasurableSet s → (∀ g, a g ⁻¹' s =ᵐ[bernoulliMeasure Γ] s) →
        bernoulliMeasure Γ s = 0 ∨ bernoulliMeasure Γ sᶜ = 0) ∧
      ∀ᵐ x ∂(bernoulliMeasure Γ), ∀ y ∈ range (fun k : Γ => shift k x),
        range (fun g => a g y) ⊆ range fun k : Γ => shift k x := by
  obtain ⟨a, ha, ho⟩ := exists_action Γ hΓ
  refine ⟨a, ha.mp, ha.free, fun s hs hinv => ha.ergodic_ae hs hinv, ?_⟩
  filter_upwards [ae_all_iff.2 fun k : Γ => (shift_mp k).quasiMeasurePreserving.ae ho] with x hx
  rintro _ ⟨k, rfl⟩ _ ⟨g, rfl⟩
  obtain ⟨h, hh⟩ := hx k g
  exact ⟨h * k, (mul_smul h k x).trans hh.symm⟩

end Main

end GaboriauLyons
