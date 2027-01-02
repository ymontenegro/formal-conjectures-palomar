module

public import Mathlib.Combinatorics.Matroid.Constructions

/-! Teorema 1.2 de Bérczi, Chandrasekaran, Király y Szabo, parte existencial. -/

@[expose] public section

open Set Matroid
open scoped Function

universe u
namespace Coherent

variable {α : Type u}

/-- La hipótesis permite que un elemento esté en varios conjuntos. -/
def Cover (M : Matroid α) (T : Set α) (k : ℕ) : Prop :=
  ∃ F : Fin k → Set α, (∀ i, M.Indep (F i)) ∧ T = ⋃ i, F i

/-- Las clases son disjuntas y cubren exactamente T. Podemos dejar índices vacíos. -/
def Part {ι : Type*} (T : Set α) (F : ι → Set α) : Prop :=
  Pairwise (Disjoint on F) ∧ T = ⋃ i, F i

def IsCoherent (M : Matroid α) (X Y F : Set α) : Prop :=
  M.Indep (F \ X) ∧ M.Indep (F \ Y)

def Coloring (M : Matroid α) (X Y : Set α) (n : ℕ) : Prop :=
  ∃ F : Fin n → Set α, Part M.E F ∧ ∀ i, IsCoherent M X Y (F i)

def bound (k : ℕ) : ℕ := k + (k + 1) / 2

/-- Se exige finitud de E. El tipo ambiente puede ser infinito. -/
def Challenge : Prop :=
  ∀ {α : Type u} (M : Matroid α) [M.Finite] (X Y : Set α) (k : ℕ),
    X ⊆ M.E → Y ⊆ M.E → 1 ≤ k →
    Cover M (M.E \ X) k → Cover M (M.E \ Y) k → Coloring M X Y (bound k)

section Ejemplos

example : bound 1 = 2 ∧ bound 2 = 3 ∧ bound 3 = 5 := by decide

-- En el matroide libre de dos elementos, un color sirve para todo par de borrados.
example (X Y : Set Bool) :
    Cover (freeOn univ) (univ \ X) 1 ∧ Cover (freeOn univ) (univ \ Y) 1 ∧
    Coloring (freeOn univ) X Y 1 := by
  have h (A : Set Bool) : Cover (freeOn univ) (univ \ A) 1 :=
    ⟨fun _ ↦ univ \ A, fun _ ↦ freeOn_indep (subset_univ _), (iUnion_const _).symm⟩
  exact ⟨h X, h Y, fun _ ↦ univ,
    ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, (iUnion_const _).symm⟩,
    fun _ ↦ ⟨freeOn_indep (subset_univ _), freeOn_indep (subset_univ _)⟩⟩

-- Un lazo en X ∩ Y se puede colorear. Con k = 0 fallaría la conclusión.
example :
    let M := loopyOn (univ : Set Unit)
    Cover M (M.E \ univ) 0 ∧ Cover M (M.E \ univ) 1 ∧
      Coloring M univ univ 1 ∧ ¬ Coloring M univ univ (bound 0) := by
  intro M
  have h (k : ℕ) : Cover M (M.E \ univ) k :=
    ⟨fun _ ↦ ∅, fun _ ↦ M.empty_indep, by simp⟩
  refine ⟨h 0, h 1, ⟨fun _ ↦ univ,
    ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, (iUnion_const _).symm⟩,
    fun _ ↦ by simp [IsCoherent]⟩, ?_⟩
  rintro ⟨F, ⟨_, hF⟩, _⟩
  change (univ : Set Unit) = ⋃ i : Fin 0, F i at hF
  obtain ⟨i, _⟩ := mem_iUnion.mp (hF.subset (mem_univ ()))
  exact i.elim0

end Ejemplos

end Coherent
