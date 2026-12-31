/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Main

@[expose] public section

/-!
# Solution

The two statements of `Challenge.lean`, with the definitions of `GaboriauLyons.Statement`.
-/

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace GaboriauLyons

/-- **Gaboriau–Lyons, Theorem 1.** For every countable nonamenable group `Γ` there is an essentially
free ergodic measure-preserving action of `F₂` on `([0,1]^Γ, Lebesgue^Γ)` such that, for almost
every `x`, the `F₂`-orbit of `x` is contained in its orbit under the Bernoulli action of `Γ`. -/
theorem exists_free_ergodic_action (Γ : Type) [Group Γ] [Countable Γ] (hΓ : ¬ Amenable Γ) :
    ∃ a : FreeGroup (Fin 2) →* Equiv.Perm (Γ → I), IsFreeErgodicAction (bernoulliMeasure Γ) a ∧
      ∀ᵐ x ∂(bernoulliMeasure Γ), ∀ g, ∃ h : Γ, a g x = shift h x :=
  Main.exists_action Γ hΓ

/-- **Gaboriau–Lyons, Theorem 1, in terms of orbits.** The same theorem with its conclusion written
out: the action preserves the measure, is essentially free, is ergodic with respect to the sets that
are invariant up to null sets, and almost every orbit of the Bernoulli action of `Γ` contains the
`F₂`-orbit of each of its points. -/
theorem exists_orbit_decomposition (Γ : Type) [Group Γ] [Countable Γ] (hΓ : ¬ Amenable Γ) :
    ∃ a : FreeGroup (Fin 2) →* Equiv.Perm (Γ → I),
      (∀ g, MeasurePreserving (a g) (bernoulliMeasure Γ) (bernoulliMeasure Γ)) ∧
      (∀ᵐ x ∂(bernoulliMeasure Γ), ∀ g, a g x = x → g = 1) ∧
      (∀ s, MeasurableSet s → (∀ g, a g ⁻¹' s =ᵐ[bernoulliMeasure Γ] s) →
        bernoulliMeasure Γ s = 0 ∨ bernoulliMeasure Γ sᶜ = 0) ∧
      ∀ᵐ x ∂(bernoulliMeasure Γ), ∀ y ∈ range (fun k : Γ => shift k x),
        range (fun g => a g y) ⊆ range fun k : Γ => shift k x :=
  Main.exists_orbits Γ hΓ

end GaboriauLyons
