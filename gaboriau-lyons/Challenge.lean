/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# The Gaboriau–Lyons theorem

Reference: D. Gaboriau and R. Lyons, *A measurable-group-theoretic solution to von Neumann's
problem*, Invent. Math. 177 (2009), 533–540, arXiv:0711.1643, Theorem 1.

For every countable nonamenable group `Γ` there is an essentially free ergodic measure-preserving
action of the free group `F₂` on `([0,1]^Γ, Lebesgue^Γ)` such that almost every orbit of the
Bernoulli action of `Γ` decomposes into orbits of `F₂`.

## Conventions

* `Γ` is a countable group without topology, in `Type`. Every countable group is isomorphic to one
  in `Type`.
* A group is amenable if it has a left-invariant finitely additive probability on all its subsets.
* `I` is the unit interval, and `volume` on `I` is Lebesgue measure.
* An action of `F₂ = FreeGroup (Fin 2)` is a homomorphism to the permutations of the space. Each of
  them is required to be measurable and measure-preserving.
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

/-- **Gaboriau–Lyons, Theorem 1.** For every countable nonamenable group `Γ` there is an essentially
free ergodic measure-preserving action of `F₂` on `([0,1]^Γ, Lebesgue^Γ)` such that, for almost
every `x`, the `F₂`-orbit of `x` is contained in its orbit under the Bernoulli action of `Γ`. -/
theorem exists_free_ergodic_action (Γ : Type) [Group Γ] [Countable Γ] (hΓ : ¬ Amenable Γ) :
    ∃ a : FreeGroup (Fin 2) →* Equiv.Perm (Γ → I), IsFreeErgodicAction (bernoulliMeasure Γ) a ∧
      ∀ᵐ x ∂(bernoulliMeasure Γ), ∀ g, ∃ h : Γ, a g x = shift h x := by
  sorry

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
        range (fun g => a g y) ⊆ range fun k : Γ => shift k x := by
  sorry

end GaboriauLyons
