module

import Statement

/-! Pruebas de las hipótesis y la conclusión sin usar la solución. -/
open Matroid OMA.S_finance_matroid_buyer_pricing

namespace Precios.Ejemplos

/-- Incluye el mercado vacío y un solo artículo con uno de los compradores de rango cero.
El precio fuera del suelo es arbitrario. -/
theorem extremos {α : Type} [Fintype α] (S : Set α) (p : α → ℝ) :
    (freeOn S).IsStronglyBaseOrderable ∧ (loopyOn S).IsStronglyBaseOrderable ∧
    (∃ B₁ B₂, (freeOn S).IsBase B₁ ∧ (loopyOn S).IsBase B₂ ∧
      Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S) ∧
    (∀ X, IsCheapestBase (freeOn S) p X → (loopyOn S).IsBase (S \ X)) ∧
    (∀ Y, IsCheapestBase (loopyOn S) p Y → (freeOn S).IsBase (S \ Y)) := by
  refine ⟨freeOn_isStronglyBaseOrderable _, loopyOn_isStronglyBaseOrderable _,
    ⟨S, ∅, by simp⟩, ?_, ?_⟩
  · intro X h
    simp [freeOn_isBase_iff.mp h.1]
  · intro Y h
    simp [loopyOn_isBase_iff.mp h.1]

example := extremos (∅ : Set (Fin 0)) (fun _ => 0)
example := extremos ({true} : Set Bool) (fun b => if b then 0 else -7)

private abbrev U := unifOn (Set.univ : Set Bool) 1

private theorem bases (X : Set Bool) : U.IsBase X ↔ ∃ b, X = {b} := by
  have h : (↑(1 : ℕ) : ℕ∞) ≤ (Set.univ : Set Bool).encard := by simp
  rw [unifOn_isBase_iff_of_le h, and_iff_right (Set.subset_univ X)]
  simp [Set.encard_eq_one]

/-- Dos artículos intercambiables, ambos compradores de rango uno.
Con precio cero las dos bases empatan y cada complemento es una base. -/
example :
    U.IsStronglyBaseOrderable ∧
    (∃ B₁ B₂, U.IsBase B₁ ∧ U.IsBase B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Set.univ) ∧
    (∀ b : Bool, IsCheapestBase U (fun _ => 0) {b}) ∧
    (∀ X, IsCheapestBase U (fun _ => 0) X → U.IsBase (Set.univ \ X)) := by
  refine ⟨unifOn_isStronglyBaseOrderable _ _, ⟨{true}, {false},
    (bases _).mpr ⟨_, rfl⟩, (bases _).mpr ⟨_, rfl⟩, by simp, ?_⟩, ?_, ?_⟩
  · ext b
    cases b <;> simp
  · exact fun b => ⟨(bases _).mpr ⟨b, rfl⟩, by simp [price]⟩
  · intro X h
    obtain ⟨b, rfl⟩ := (bases X).mp h.1
    refine (bases _).mpr ⟨!b, ?_⟩
    ext a
    cases a <;> cases b <;> simp

end Precios.Ejemplos
