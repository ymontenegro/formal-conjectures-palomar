/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Swaps
public import EdgeRanks.Score

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S F D C U : Set V} {T : Finset V}
variable {x y v : V} {P Q : G.Walk x y} {k : ℕ} {R : Finset (V × V)}

omit [Fintype V] in
theorem entry_full {H : SimpleGraph V} {A : Set V} : Entry H F F A :=
  fun _ _ _ h _ _ => h

theorem retain_outside (h : Side (G.deleteEdges P.edgeSet) S T D)
    (hv : v ∉ D) (ht : v ∉ T)
    (hd : Detour P Q C U) (hc : C ⊆ D)
    (hr : Repairs (G.deleteEdges Q.edgeSet) (D ∪ (T : Set V)) C (T ×ˢ T)) :
    rank (G.deleteEdges P.edgeSet) S k v ≤ rank (G.deleteEdges Q.edgeSet) S k v := by
  by_cases hs : v ∈ S
  · rw [rank_core hs, rank_core hs]
  have hne : v ∉ D ∪ (T : Set V) := fun h => h.elim hv ht
  have hdis : Disjoint ((G.deleteEdges P.edgeSet).neighborSet v) D := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact hne (h.2.2.2 w hw' v (show (G.deleteEdges P.edgeSet).Adj v w from hw).symm)
  obtain ⟨R', _, hsub, hplan⟩ := plan_fan hne hs (entry_side h hdis)
    (entry_side h h.2.1.symm) (hasRank_rank (k := k))
  apply rank_ge rank_le
  exact hplan Q C U hd (hc.trans Set.subset_union_left)
    (hr.subset (fun z hz => Finset.mem_product.mpr (hsub z hz)))

def Need (G : SimpleGraph V) {x y : V} (P : G.Walk x y) (S F : Set V)
    (k : ℕ) (v : V) (R : Finset (V × V)) : Prop :=
  R.card ≤ k ∧ (∀ z ∈ R, z.1 ∈ F ∧ z.2 ∈ F) ∧
  ∀ (Q : G.Walk x y) (C U : Set V), Detour P Q C U → C ⊆ F →
    Repairs (G.deleteEdges Q.edgeSet) F C R →
      rank (G.deleteEdges P.edgeSet) S k v ≤ rank (G.deleteEdges Q.edgeSet) S k v

theorem need_at (P : G.Walk x y) (S F : Set V) (k : ℕ) (v : V) (hv : v ∉ F) :
    ∃ R, Need G P S F k v R := by
  by_cases hs : v ∈ S
  · refine ⟨∅, by simp, by simp, fun Q _ _ _ _ _ => ?_⟩
    rw [rank_core hs, rank_core hs]
  obtain ⟨R', hl, he, hr⟩ := plan_fan (P := P) hv hs entry_full entry_full (hasRank_rank (k := k))
  exact ⟨R', hl.trans rank_le, he, fun Q C U hd hc hr' => rank_ge rank_le (hr Q C U hd hc hr')⟩

/-- At most k requests per cut vertex, without disjointness across fans. -/
theorem cut_requests (P : G.Walk x y) (S F : Set V) (k : ℕ) (T : Finset V)
    (ht : ∀ v ∈ T, v ∉ F) :
    ∃ R : Finset (V × V), R.card ≤ k * T.card ∧ (∀ z ∈ R, z.1 ∈ F ∧ z.2 ∈ F) ∧
      ∀ (Q : G.Walk x y) (C U : Set V), Detour P Q C U → C ⊆ F →
        Repairs (G.deleteEdges Q.edgeSet) F C R →
          ∀ v ∈ T, rank (G.deleteEdges P.edgeSet) S k v ≤ rank (G.deleteEdges Q.edgeSet) S k v := by
  have hall (v : V) : ∃ R : Finset (V × V), v ∈ T → Need G P S F k v R := by
    by_cases hv : v ∈ T
    · obtain ⟨R', h⟩ := need_at P S F k v (ht v hv)
      exact ⟨R', fun _ => h⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose f hf using hall
  refine ⟨T.biUnion f, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact Finset.card_biUnion_le_card_mul T f k (fun v hv => (hf v hv).1)
  · intro z hz
    obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp hz
    exact (hf v hv).2.1 _ h
  · intro Q C U hd hc hr v hv
    exact (hf v hv).2.2 Q C U hd hc (hr.subset
      fun _ h => Finset.mem_biUnion.mpr ⟨v,hv,h⟩)

omit [Fintype V] in
theorem same_core (hp : Candidate P S k) (hd : Detour P Q C U) (hs : Disjoint S C) :
    Candidate Q S k := by
  refine ⟨hd.1, hd.2.1, hp.size, fun T ht a ha hat b hb hbt => ?_⟩
  exact transfer (Set.Subset.refl _) (fun _ h1 _ h2 =>
    hd.kept (Set.disjoint_left.mp hs h1.1) (Set.disjoint_left.mp hs h2.1))
    (hp.stable T ht a ha hat b hb hbt)

end LovaszPathRemoval.Edge
