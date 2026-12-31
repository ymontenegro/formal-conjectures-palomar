/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Definitions of the statements

They are the same as in `Challenge.lean`.
-/

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace GaboriauLyons

/-- `Γ` is amenable: there is a finitely additive probability on all subsets of `Γ` that is
invariant under left translations. -/
def Amenable (Γ : Type*) [Group Γ] : Prop :=
  ∃ m : Set Γ → ℝ≥0∞, m univ = 1 ∧ (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
    ∀ (g : Γ) (s : Set Γ), m ((g * ·) '' s) = m s

/-- The Bernoulli action of `Γ` on `[0,1]^Γ`: `(g • x) k = x (g⁻¹ * k)`. -/
def shift {Γ : Type*} [Group Γ] (g : Γ) (x : Γ → I) : Γ → I := fun k => x (g⁻¹ * k)

/-- The product of the Lebesgue measures on `[0,1]^Γ`. -/
noncomputable def bernoulliMeasure (Γ : Type*) : Measure (Γ → I) :=
  Measure.infinitePi fun _ => volume

/-- The action `a` of `F₂` on `(X, μ)` preserves the measure and is essentially free and ergodic. -/
structure IsFreeErgodicAction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a : FreeGroup (Fin 2) →* Equiv.Perm X) : Prop where
  /-- Every element acts by a measurable map that preserves the measure. -/
  mp : ∀ g, MeasurePreserving (a g) μ μ
  /-- Almost every point has trivial stabilizer. -/
  free : ∀ᵐ x ∂μ, ∀ g, a g x = x → g = 1
  /-- Every invariant measurable set is null or conull. -/
  ergodic : ∀ s, MeasurableSet s → (∀ g, a g ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0

end GaboriauLyons
