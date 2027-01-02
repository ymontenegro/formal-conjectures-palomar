module

public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Precios para dos compradores

Adaptación de OMA, enunciado de @nlhoahiep (Apache-2.0).
Se conservan las definiciones de precio y de base más barata. Al enunciado
de OMA se añaden las dos hipótesis de orden fuerte del teorema 2 de
Bérczi, Kakimura y Kobayashi (arXiv:2007.08759, §4).
-/

@[expose] public section

namespace OMA.S_finance_matroid_buyer_pricing

open scoped Classical

/-- Precio total de un conjunto de artículos. -/
noncomputable def price {α : Type} [Fintype α] (p : α → ℝ) (X : Set α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (· ∈ X), p x

/-- Base de precio mínimo, con todos los posibles empates. -/
def IsCheapestBase {α : Type} [Fintype α] (M : Matroid α) (p : α → ℝ) (X : Set α) : Prop :=
  M.IsBase X ∧ ∀ X', M.IsBase X' → price p X ≤ price p X'

/-- Parte del teorema 2 correspondiente a la conjetura 1. -/
def Challenge : Prop :=
  ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    M₁.IsStronglyBaseOrderable → M₂.IsStronglyBaseOrderable →
    (∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S) →
    ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y)

end OMA.S_finance_matroid_buyer_pricing
