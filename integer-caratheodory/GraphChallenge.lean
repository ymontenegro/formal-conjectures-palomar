module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Teorema 4 de Cook, Fonlupt y Schrijver -/

@[expose] public section
namespace CFS.Graph
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

def indicator (Q : Finset V) (v : V) : ℕ := if v ∈ Q then 1 else 0

/-- Cardinalidad con multiplicidad. -/
def cost (c : Finset V → ℕ) : ℕ := ∑ Q, c Q

/-- Número de cliques distintas utilizadas. -/
def distinct (c : Finset V → ℕ) : ℕ := (univ.filter (fun Q => c Q ≠ 0)).card

/-- Una familia con repeticiones, indexada por todos los subconjuntos de vértices. -/
structure Covers (G : SimpleGraph V) (w : V → ℕ) (c : Finset V → ℕ) : Prop where
  clique : ∀ Q, c Q ≠ 0 → G.IsClique (Q : Set V)
  covers : ∀ v, w v ≤ ∑ Q, c Q * indicator Q v

/-- Definición de la p. 67. Para cada subgrafo inducido en U, un cubrimiento
de U por cliques de U y un conjunto independiente en U tienen el mismo tamaño.
Por dualidad débil son respectivamente mínimo y máximo. -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ U : Finset V, ∃ (c : Finset V → ℕ) (I : Finset V),
    Covers G (indicator U) c ∧ (∀ Q, c Q ≠ 0 → Q ⊆ U) ∧
    I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧ cost c = I.card

def TheoremFour : Prop :=
  ∀ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V), IsPerfect G →
    ∀ w : V → ℕ, ∃ c, Covers G w c ∧
      (∀ d, Covers G w d → cost c ≤ cost d) ∧ distinct c ≤ Fintype.card V

end CFS.Graph
