/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Cut

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

variable [Fintype V] {x y : V} {B : Set V} {P : G.Walk x y}

/-- A smallest component outside the path and core forces a cut of size
at most four. The argument adapts Section 3 of Chen, Gould and Yu,
*Graph connectivity after path removal* (2003), Theorem 8. We optimize
over induced paths and use a sum of vertex weights to compare detours. -/
theorem Best.no_component (h : Best P B) (hG : G.IsKConnected 5)
    {c : V} (hc : c ∈ rest P B)
    (hmin : ∀ d ∈ rest P B, (piece G (rest P B) c).ncard ≤ (piece G (rest P B) d).ncard) :
    False := by
  let A := rest P B
  let C := piece G A c
  have hsub : C ⊆ A := piece_sub G hc
  have hconn (u : V) (hu : u ∈ C) (v : V) (hv : v ∈ C) : RIn G A u v :=
    (RIn.symm hu).trans hv
  have hconn' (u : V) (hu : u ∈ C) (v : V) (hv : v ∈ C) : RIn G C u v :=
    (hconn u hu v hv).mono_of fun _ hr => RIn.trans hu hr
  obtain ⟨w, hw, hcw⟩ := h.contact h.toFeasible hsub hconn
  obtain ⟨i, j, hij, hj, bounds, ends⟩ := extremes P C
  obtain ⟨Q, hq, hi, hdet⟩ := detour h.path hij hj hconn' ends
  have hQ : Feasible Q B := by
    refine ⟨hq, hi, ?_, h.size, h.robust⟩
    intro v hv hmem
    rcases hdet v hmem with he | he
    · exact (hsub he).2 hv
    · exact h.offPath hv he.1
  have keep : A \ C ⊆ rest Q B := by
    intro v hv
    refine ⟨fun he => ?_, hv.1.2⟩
    rcases hdet v he with hvc | hvc
    · exact hv.2 hvc
    · exact hv.1.1 hvc.1
  have hm : middle P i j ⊆ rest Q B := by
    intro v hv
    have hP := middle_on hv
    refine ⟨fun he => ?_, fun hb => h.offPath hb hP⟩
    rcases hdet v he with hvc | hvc
    · exact (hsub hvc).1 hP
    · exact hvc.2 hv
  obtain ⟨z, hz, hmz⟩ := h.contact hQ hm (middle_connected hj hm)
  refine impossible_cut hG h.toFeasible (C := C) ⟨c, RIn.rfl'⟩ hsub hj bounds hw hz ?_ ?_
  · intro u hu v hv ha
    by_cases hvb : v ∈ B
    · exact Or.inr (hcw u hu v hvb ha)
    · exact Or.inl (RIn.tail hu (hsub hu) ⟨hv, hvb⟩ ha)
  · intro u hu v hv ha
    by_cases hvb : v ∈ B
    · exact Or.inr (hmz u hu v hvb ha)
    · left
      by_contra hvc
      have hvA : v ∈ A := ⟨hv, hvb⟩
      have hnew : u ∉ A := fun h' => h'.1 (middle_on hu)
      have hbetter := mass_detour hc ⟨hvA, hvc⟩ (hmin v hvA) keep (hm hu) hnew ha.symm
      exact (h.greatest Q hQ).not_gt hbetter

theorem Best.exhausts (h : Best P B) (hG : G.IsKConnected 5) :
    B = {v | v ∉ P.support} := by
  classical
  refine Set.Subset.antisymm (fun _ hv => h.offPath hv) ?_
  intro v hv
  by_contra hvb
  have hn : (rest P B).toFinset.Nonempty := ⟨v, Set.mem_toFinset.mpr ⟨hv, hvb⟩⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ (fun d => (piece G (rest P B) d).ncard) hn
  exact h.no_component hG (Set.mem_toFinset.mp hc)
    (fun d hd => hmin d (Set.mem_toFinset.mpr hd))

theorem exists_induced_path_isKConnected_two [DecidableEq V] (hG : G.IsKConnected 5) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.induce {v | v ∉ P.support}) 2 := by
  obtain ⟨P, B, h⟩ := exists_best hG x y
  obtain rfl := h.exhausts hG
  exact ⟨P, h.path, h.induced, h.robust.isKConnected h.size⟩

end LovaszPathRemoval
