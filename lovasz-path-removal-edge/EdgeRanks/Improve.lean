/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Gain

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F S C U D J : Set V} {T : Finset V}
variable {L : V → Set V} {f : V → V} {R : Finset (V × V)} {M : V → V → Set V}
variable {b c v x y : V} {P Q : G.Walk x y} {k : ℕ}

/-- The extra route uses the restored crossing edge. Even with an empty cut
there is one route and therefore a strict increase from rank zero. -/
theorem improve (hp : Best P S k) (hm : T.card < k)
    (hd : MaxSide (G.deleteEdges P.edgeSet) S T D)
    (hmin : ∀ z ∈ D, rank (G.deleteEdges P.edgeSet) S k z = T.card)
    (hh : Detour P Q C J) (hc : C ⊆ F) (hf : F ⊆ D)
    (h : Access (G.deleteEdges P.edgeSet) D F T f L)
    (hnet : Network (G.deleteEdges Q.edgeSet) F C U R M)
    (htip : ∀ i ∈ T, f i ∈ U)
    (hpairs : ∀ i ∈ T, ∀ j ∈ T, (f i, f j) ∈ R)
    (hcut : ∀ u ∈ T, rank (G.deleteEdges P.edgeSet) S k u ≤
      rank (G.deleteEdges Q.edgeSet) S k u)
    (hb : b ∈ F) (hbu : b ∈ U) (hbn : ∀ i ∈ T, f i ≠ b)
    (hcd : c ∉ D) (hct : c ∉ T) (he : (G.deleteEdges Q.edgeSet).Adj b c)
    (hv : v ∈ F) (hvn : ∀ i ∈ T, f i ≠ v) (hbv : b ≠ v)
    (hvb : (v,b) ∈ R) (hvt : ∀ i ∈ T, (v,f i) ∈ R) : False := by
  have ha := h.keep hh hc (fun i hi => hnet.avoid _ (htip i hi))
  have ho := hd.to_core hcd hct
  rw [← Finset.coe_insert] at ho
  have houter := ho.keep hh (hc.trans hf)
  have ext := ha.extend hf hb hcd hct hbn he
  have hg : HasRank (G.deleteEdges Q.edgeSet) S v (insert c T).card := by
    refine hnet.gain ext hf ?_ ?_ ?_ houter
    · intro i hi
      by_cases e : i = c
      · simpa only [ite_eq_left e] using hbu
      · rw [ite_eq_right e]
        exact htip i ((Finset.mem_insert.mp hi).resolve_left e)
    · intro i hi
      by_cases e : i = c
      · simpa only [ite_eq_left e] using hbv
      · rw [ite_eq_right e]
        exact hvn i ((Finset.mem_insert.mp hi).resolve_left e)
    · intro i hi
      by_cases e : i = c
      · simpa only [ite_eq_left e] using hvb
      · rw [ite_eq_right e]
        exact hvt i ((Finset.mem_insert.mp hi).resolve_left e)
  rw [Finset.card_insert_of_notMem hct] at hg
  have hsc : Disjoint S C := hd.1.2.1.symm.mono_right (hc.trans hf)
  have hq := same_core hp.toCandidate hh hsc
  have hrepair := hnet.pairs ha htip hf hc hd.1.2.2.1 hpairs
  have hle := hp.no_gain hq (hmin v (hf hv))
  have hge := rank_ge (show T.card + 1 ≤ k from hm) hg
  apply (Nat.not_succ_le_self _)
  refine hge.trans (hle ?_)
  intro u hu
  by_cases ht : u ∈ T
  · exact hcut _ ht
  have hnot : u ∉ D := fun h => hu.ne (hmin u h).symm
  exact retain_outside hd.1 hnot ht hh (hc.trans hf) hrepair

end LovaszPathRemoval.Edge
