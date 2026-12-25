/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-!
# The stability number of a digraph

We use `D.toSimpleGraphInclusive.indepNum` of Mathlib. It is the largest size of a set of vertices
with no arc between two distinct elements. Loops do not count.
-/

@[expose] public section

namespace Thomasse
variable {V : Type*} [Fintype V] (D : Digraph V)

/-- Stable sets have at most `indepNum` elements. -/
theorem card_le_indepNum (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) :
    S.card ≤ D.toSimpleGraphInclusive.indepNum := by
  refine SimpleGraph.IsIndepSet.card_le_indepNum (t := S) fun u hu v hv huv h => ?_
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
  · exact hS u hu v hv huv h
  · exact hS v hv u hu huv.symm h

omit [Fintype V] in
/-- Some stable set has exactly `indepNum` elements. -/
theorem exists_card_eq_indepNum :
    ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) ∧
      S.card = D.toSimpleGraphInclusive.indepNum := by
  obtain ⟨S, hS⟩ := D.toSimpleGraphInclusive.exists_isNIndepSet_indepNum
  exact ⟨S, fun u hu v hv huv h =>
    hS.isIndepSet hu hv huv ((SimpleGraph.fromRel_adj _ _ _).2 ⟨huv, .inl h⟩), hS.card_eq⟩

end Thomasse
