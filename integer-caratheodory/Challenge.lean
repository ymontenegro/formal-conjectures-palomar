module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An Integer Analogue of Carathéodory’s Theorem

Cook, Fonlupt and Schrijver (1986), Theorems 1 and 4.
-/

@[expose] public section

noncomputable section
namespace CFS

variable {ι κ : Type*}

/-- The additive inclusion of the integer lattice into real coordinate space. -/
def realVec : (ι → ℤ) →+ (ι → ℝ) where
  toFun v j := v j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] theorem realVec_apply (v : ι → ℤ) (j : ι) : realVec v j = (v j : ℝ) := rfl

/-- Real dimension of the span of the generators, allowing redundancy. -/
def coneDim (a : κ → ι → ℤ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (realVec ∘ a)))

variable [Fintype κ] (a : κ → ι → ℤ)

/-- The real cone of nonnegative linear combinations. -/
def InRealCone (x : ι → ℝ) : Prop :=
  ∃ y : κ → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i • realVec (a i) = x

/-- The intersection of the cone and its negative contains only the origin. -/
def ConePointed : Prop :=
  ∀ x, InRealCone a x → InRealCone a (-x) → x = 0

/-- Every lattice point in the cone is a natural combination of the given vectors.
Zero and redundant generators are allowed. -/
def IsHilbertBasis : Prop :=
  ∀ w : ι → ℤ, InRealCone a (realVec w) → ∃ y : κ → ℕ, ∑ i, y i • a i = w

/-- Theorem 1. At most 2n − 1 indices have positive coefficients, for n ≥ 1. -/
def TheoremOne : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℤ),
    IsHilbertBasis a → ConePointed a → 0 < coneDim a →
    ∀ w : ι → ℤ, InRealCone a (realVec w) →
    ∃ y : κ → ℕ, (∑ i, y i • a i = w) ∧
      (Finset.univ.filter (fun i => y i ≠ 0)).card ≤ 2 * coneDim a - 1

end CFS
end

namespace CFS

/-- Every integer point of a pointed rational cone of positive dimension n
has a representation using at most 2n − 1 indices of a given Hilbert basis. -/
theorem solved : TheoremOne := by
  sorry

end CFS

namespace CFS.Graph
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The zero-one indicator of a set of vertices. -/
def indicator (Q : Finset V) (v : V) : ℕ := if v ∈ Q then 1 else 0

/-- Total number of cliques counted with multiplicity. -/
def cost (c : Finset V → ℕ) : ℕ := ∑ Q, c Q

/-- Number of distinct cliques with positive multiplicity. -/
def distinct (c : Finset V → ℕ) : ℕ := (univ.filter (fun Q => c Q ≠ 0)).card

/-- A multiset of cliques that covers each vertex at least as often as its weight. -/
structure Covers (G : SimpleGraph V) (w : V → ℕ) (c : Finset V → ℕ) : Prop where
  clique : ∀ Q, c Q ≠ 0 → G.IsClique (Q : Set V)
  covers : ∀ v, w v ≤ ∑ Q, c Q * indicator Q v

/-- On every induced subgraph a clique cover and an independent set of equal size exist.
By weak duality they attain the minimum and maximum, respectively. -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ U : Finset V, ∃ (c : Finset V → ℕ) (I : Finset V),
    Covers G (indicator U) c ∧ (∀ Q, c Q ≠ 0 → Q ⊆ U) ∧
    I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧ cost c = I.card

/-- Theorem 4. Minimize total multiplicity while bounding the support. -/
def TheoremFour : Prop :=
  ∀ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V), IsPerfect G →
    ∀ w : V → ℕ, ∃ c, Covers G w c ∧
      (∀ d, Covers G w d → cost c ≤ cost d) ∧ distinct c ≤ Fintype.card V

/-- A perfect graph on n vertices has an optimal cover for each natural weight
function using at most n distinct cliques. Cost counts multiplicity. -/
theorem solved_four : TheoremFour := by
  sorry

end CFS.Graph
