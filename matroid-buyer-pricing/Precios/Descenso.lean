module

public import Precios.Ciclo
public import Precios.Intercambio
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.TautoSet

/-! Del ciclo a dos descomposiciones del mismo multiconjunto de artículos. -/

@[expose] public section

namespace Precios

open FinanceDV Set

variable {α : Type} {M N : Matroid α} {S C D : Set α}

/-- En el ciclo más corto, cada arco de un sentido es el único de ese
sentido entre su origen y los vértices de llegada del ciclo. Por tanto
se pueden intercambiar bloques enteros, en una base por cada matroide. -/
theorem exchange_of_cycle (hM : M.E = S) (hN : N.E = S)
    (hC : M.IsBase C) (hD : N.IsBase D)
    (hcyc : ∃ x, Relation.TransGen (ExchangeEdge M N S C D) x x) :
    ∃ U W : Set α, U.Nonempty ∧ U ⊆ C ∩ D ∧ W ⊆ S \ (C ∪ D) ∧
      M.IsBase ((C \ U) ∪ W) ∧ N.IsBase ((D \ U) ∪ W) := by
  have hdisj : Disjoint (C ∩ D) (S \ (C ∪ D)) :=
    disjoint_left.mpr fun _ hx hy => hy.2 (Or.inl hx.1)
  have hbip : ∀ u v, ExchangeEdge M N S C D u v →
      (u ∈ C ∩ D ∧ v ∈ S \ (C ∪ D)) ∨ (u ∈ S \ (C ∪ D) ∧ v ∈ C ∩ D) := by
    rintro _ _ (⟨hu, hv, _⟩ | ⟨hu, hv, _⟩)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  obtain ⟨k, hk, a, b, ia, ib, ha, hb, hm, hn⟩ :=
    exists_shortest_chordless_cycle_of_transGen hdisj hbip hcyc
  refine ⟨range a, range b, ⟨_, ⟨⟨0, hk⟩, rfl⟩⟩, range_subset_iff.mpr ha,
    range_subset_iff.mpr hb, ?_, ?_⟩
  · refine isBase_of_unique_matching hC a b ia ib (fun i => (ha i).1) ?_ ?_
    · intro i
      rw [hM]
      exact ⟨(hb i).1, fun h => (hb i).2 (Or.inl h)⟩
    · intro i j
      refine ⟨fun h => (hm i j).mp (.inl ⟨ha j, hb i, h⟩), fun he => ?_⟩
      rcases (hm i j).mpr he with h | h
      · exact h.2.2
      · exact (disjoint_left.mp hdisj (ha j) h.1).elim
  · -- El segundo emparejamiento empieza un índice después.
    have rot (i : Fin k) : finRotate k i = ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ := by
      rw [finRotate_apply]
      exact Fin.ext (Nat.add_mod_mod i.val 1 k)
    rw [← (finRotate k).surjective.range_comp b]
    refine isBase_of_unique_matching hD a (b ∘ finRotate k) ia
      (ib.comp (finRotate k).injective) (fun i => (ha i).2) ?_ ?_
    · intro i
      rw [hN]
      exact ⟨(hb _).1, fun h => (hb (finRotate k i)).2 (Or.inr h)⟩
    · intro i j
      have h := hn i j
      rw [← rot] at h
      refine ⟨fun hs => h.mp (.inr ⟨hb _, ha j, hs⟩), fun he => ?_⟩
      rcases h.mpr he with hs | hs
      · exact (disjoint_left.mp hdisj hs.1 (hb _)).elim
      · exact hs.2.2

end Precios
