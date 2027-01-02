module
public import Solution

/-!
Control del tipo contra el enunciado de @nlhoahiep en OMA (Apache-2.0),
revisión 6182803d14b4de8e9241516c37842ea12a1a51d6.
Se copian sus dos definiciones en otro espacio de nombres y se insertan
las dos hipótesis del teorema 2. El cuerpo de la prueba ha de ser el
teorema local, directamente y sin adaptadores.
-/

public section
namespace Cotejo

open scoped Classical

noncomputable def price {α : Type} [Fintype α] (p : α → ℝ) (X : Set α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (· ∈ X), p x

def IsCheapestBase {α : Type} [Fintype α] (M : Matroid α) (p : α → ℝ) (X : Set α) : Prop :=
  M.IsBase X ∧ ∀ X', M.IsBase X' → price p X ≤ price p X'

theorem contrastado : ∀ (α : Type) [Fintype α] (S : Set α) (M₁ M₂ : Matroid α), M₁.E = S → M₂.E = S →
    M₁.IsStronglyBaseOrderable → M₂.IsStronglyBaseOrderable →
    (∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S) →
    ∃ p : α → ℝ, (∀ X, IsCheapestBase M₁ p X → M₂.IsBase (S \ X)) ∧
      ∀ Y, IsCheapestBase M₂ p Y → M₁.IsBase (S \ Y) :=
  OMA.S_finance_matroid_buyer_pricing.main_of_stronglyBaseOrderable

#print axioms contrastado
#print axioms Precios.Matching.bicolor
#print axioms Precios.common_decomposition
#print axioms Precios.exchange_of_cycle
#print axioms Precios.improve_of_cycle
#print axioms Precios.acyclic_of_minimum
#print axioms Matroid.IsStronglyBaseOrderable.dual
#print axioms OMA.R_finance_matroid_buyer_pricing_R1.prices_of_acyclic

end Cotejo
