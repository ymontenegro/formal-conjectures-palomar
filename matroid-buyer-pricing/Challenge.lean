/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Prices for two strongly base-orderable matroids

Theorem 2 of Bérczi, Kakimura and Kobayashi, arXiv:2007.08759, for Conjecture 1.
Adapted from the OMA statement by @nlhoahiep under Apache 2.0. Both matroids
are assumed strongly base-orderable. The definition below is an excerpt from
PaperLib, Combinatorics/MatroidColoring/BaseOrderable.lean, lines 84–86.
-/

@[expose] public section

namespace Matroid
variable {α : Type*}

/-- For every two bases, one bijection exchanges every subset of the first
base for its image in the second, preserving the base property. -/
def IsStronglyBaseOrderable (M : Matroid α) : Prop :=
  ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
    ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ φ '' X)

end Matroid

namespace OMA.S_finance_matroid_buyer_pricing

open scoped Classical

/-- Total price of a set of items. -/
noncomputable def price {α : Type} [Fintype α] (p : α → ℝ) (X : Set α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (· ∈ X), p x

/-- A minimum-price base, including any ties. -/
def IsCheapestBase {α : Type} [Fintype α] (M : Matroid α) (p : α → ℝ) (X : Set α) : Prop :=
  M.IsBase X ∧ ∀ X', M.IsBase X' → price p X ≤ price p X'

/-- The same vector of real prices must work for both buyers. -/
def Challenge : Prop :=
  ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    M₁.IsStronglyBaseOrderable → M₂.IsStronglyBaseOrderable →
    (∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S) →
    ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)

/-- Every cheapest base of either buyer leaves a base for the other. -/
theorem main_of_stronglyBaseOrderable : Challenge := by
  sorry

end OMA.S_finance_matroid_buyer_pricing
