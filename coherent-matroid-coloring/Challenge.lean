module

public import Mathlib.Combinatorics.Matroid.Constructions

/-! Coherent Colorings of Matroids, Theorem 1.2 (existence), Bérczi, Chandrasekaran, Király and Szabo. -/

@[expose] public section

open Set Matroid
open scoped Function

universe u
namespace Coherent

variable {α : Type u}

/-- A cover of T by k independent sets, which may overlap. -/
def Cover (M : Matroid α) (T : Set α) (k : ℕ) : Prop :=
  ∃ F : Fin k → Set α, (∀ i, M.Indep (F i)) ∧ T = ⋃ i, F i

/-- Pairwise disjoint classes with union T. Empty classes are allowed. -/
def Part {ι : Type*} (T : Set α) (F : ι → Set α) : Prop :=
  Pairwise (Disjoint on F) ∧ T = ⋃ i, F i

/-- Deleting either marked set leaves an independent set. -/
def IsCoherent (M : Matroid α) (X Y F : Set α) : Prop :=
  M.Indep (F \ X) ∧ M.Indep (F \ Y)

/-- A partition of the ground set into at most n coherent classes. -/
def Coloring (M : Matroid α) (X Y : Set α) (n : ℕ) : Prop :=
  ∃ F : Fin n → Set α, Part M.E F ∧ ∀ i, IsCoherent M X Y (F i)

/-- The ceiling of 3k/2, with natural number division. -/
def bound (k : ℕ) : ℕ := k + (k + 1) / 2

/-- Only the ground set must be finite. The two marked sets may overlap. -/
def Challenge : Prop :=
  ∀ {α : Type u} (M : Matroid α) [M.Finite] (X Y : Set α) (k : ℕ),
    X ⊆ M.E → Y ⊆ M.E → 1 ≤ k →
    Cover M (M.E \ X) k → Cover M (M.E \ Y) k → Coloring M X Y (bound k)

/-- If each deletion is k-colorable for k ≥ 1, at most ⌈3k/2⌉ coherent colors suffice. -/
theorem main : Challenge.{u} := by
  sorry

end Coherent
