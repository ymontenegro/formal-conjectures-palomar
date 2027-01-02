module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SymmDiff

/-! Teorema 1.1 de DeVos y Seymour. Las etiquetas distinguen aristas paralelas. -/
@[expose] public section
namespace TJoins
open Finset

structure Multi (V E : Type*) where
  a : E → V
  b : E → V

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : Multi V E)

def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

/-- Los dos extremos cuentan, también si coinciden. -/
def deg (J : Finset E) (v : V) : ℕ :=
  ∑ e ∈ J, (bit (G.a e = v) + bit (G.b e = v))

def cross (X : Finset V) (e : E) : ℕ :=
  bit (¬ (G.a e ∈ X ↔ G.b e ∈ X))

def cut (X : Finset V) : ℕ := ∑ e, cross G X e

def isJoin (T : Finset V) (J : Finset E) : Prop :=
  ∀ v, deg G J v % 2 = bit (v ∈ T)

def Packed (T : Finset V) (k : ℕ) : Prop :=
  ∃ J : Fin k → Finset E, (∀ i, isJoin G T (J i)) ∧ Pairwise (fun i j => Disjoint (J i) (J j))

def parityCase (T : Finset V) : Prop :=
  (∀ v, deg G univ v % 2 = 0) ∨ isJoin G T univ

def Lower (T : Finset V) (n : ℕ) : Prop :=
  ∀ X : Finset V, (X ∩ T).card % 2 = 1 → n ≤ cut G X

def Minimum (T : Finset V) (τ : ℕ) : Prop :=
  Lower G T τ ∧ ∃ X : Finset V, (X ∩ T).card % 2 = 1 ∧ cut G X = τ

/-- Se exige un testigo del mínimo. Así se evita asignar un valor a min ∅. -/
def Theorem11 (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] : Prop :=
  ∀ (G : Multi V E) (T : Finset V) (τ : ℕ), T.card % 2 = 0 →
    parityCase G T → Minimum G T τ → Packed G T (τ / 2)

end TJoins
