module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SymmDiff

/-! DeVos and Seymour, On Packing T-Joins, Theorem 1.1. -/
@[expose] public section
namespace TJoins
open Finset

/-- An undirected multigraph with two endpoints per edge label. Loops and parallel edges are allowed. -/
structure Multi (V E : Type*) where
  a : E → V
  b : E → V

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : Multi V E)

/-- The zero-one indicator of a proposition. -/
def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

/-- Degree in the selected edge set. A loop contributes twice. -/
def deg (J : Finset E) (v : V) : ℕ :=
  ∑ e ∈ J, (bit (G.a e = v) + bit (G.b e = v))

/-- One if the edge has exactly one endpoint in X, zero otherwise. -/
def cross (X : Finset V) (e : E) : ℕ :=
  bit (¬ (G.a e ∈ X ↔ G.b e ∈ X))

/-- Number of labels crossing the cut with side X. -/
def cut (X : Finset V) : ℕ := ∑ e, cross G X e

/-- The vertices of odd degree in the selected set of edges are exactly T. -/
def isJoin (T : Finset V) (J : Finset E) : Prop :=
  ∀ v, deg G J v % 2 = bit (v ∈ T)

/-- A family of k pairwise edge-disjoint T-joins. -/
def Packed (T : Finset V) (k : ℕ) : Prop :=
  ∃ J : Fin k → Finset E, (∀ i, isJoin G T (J i)) ∧ Pairwise (fun i j => Disjoint (J i) (J j))

/-- All degrees are even, or the odd-degree vertices are exactly T. -/
def parityCase (T : Finset V) : Prop :=
  (∀ v, deg G univ v % 2 = 0) ∨ isJoin G T univ

/-- Every cut with an odd number of terminals on one side has at least n edges. -/
def Lower (T : Finset V) (n : ℕ) : Prop :=
  ∀ X : Finset V, (X ∩ T).card % 2 = 1 → n ≤ cut G X

/-- A lower bound attained by a T-cut. -/
def Minimum (T : Finset V) (τ : ℕ) : Prop :=
  Lower G T τ ∧ ∃ X : Finset V, (X ∩ T).card % 2 = 1 ∧ cut G X = τ

/-- The minimum is witnessed, so the statement assigns no value to the minimum of an empty family. -/
def Theorem11 (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] : Prop :=
  ∀ (G : Multi V E) (T : Finset V) (τ : ℕ), T.card % 2 = 0 →
    parityCase G T → Minimum G T τ → Packed G T (τ / 2)

end TJoins

namespace TJoins

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A cut lower bound of 2k suffices for k indexed joins under either degree condition. -/
theorem packing_of_lower (G : Multi V E) (T : Finset V) (k : ℕ)
    (ht : T.card % 2 = 0) (hc : parityCase G T) (hl : Lower G T (2*k)) :
    Packed G T k := by
  sorry

/-- Theorem 1.1 as a family of size ⌊τ/2⌋. -/
theorem devos_seymour : Theorem11 V E := by
  sorry

open Finset

/-- Theorem 1.1 as a set of ⌊τ/2⌋ distinct joins. -/
theorem devos_seymour_set (G : Multi V E) (T : Finset V) (τ : ℕ)
    (ht : T.card % 2 = 0) (hc : parityCase G T) (hm : Minimum G T τ) :
    ∃ A : Finset (Finset E), A.card = τ / 2 ∧ (∀ J ∈ A, isJoin G T J) ∧
      (A : Set (Finset E)).PairwiseDisjoint id := by
  sorry

end TJoins
