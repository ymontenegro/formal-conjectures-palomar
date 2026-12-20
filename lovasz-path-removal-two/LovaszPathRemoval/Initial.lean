/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Seed

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

variable {x y : V}

/-- A two-edge shortcut bounds the span of all neighbours on a shortest walk.
This also applies when the vertex itself lies on the walk. -/
theorem shortest_neighbors (P : G.Walk x y) (hs : ∀ Q : G.Walk x y, P.length ≤ Q.length)
    (v : V) : ∃ T : Finset V, v ∉ T ∧ T.card ≤ 3 ∧
      ∀ w ∈ P.support, G.Adj v w → w ∈ T := by
  classical
  by_cases hit : ∃ i, i ≤ P.length ∧ G.Adj v (P.getVert i)
  · let i := Nat.find hit
    have hi : i ≤ P.length ∧ G.Adj v (P.getVert i) := Nat.find_spec hit
    let S : Finset V := {P.getVert i, P.getVert (i+1), P.getVert (i+2)}
    refine ⟨S.erase v, Finset.notMem_erase _ _,
      Finset.card_erase_le.trans Finset.card_le_three, ?_⟩
    intro w hw ha
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    have hij : i ≤ j := Nat.find_min' hit ⟨hj, ha⟩
    let Q : G.Walk x y :=
      (P.take i).append (Walk.cons hi.2.symm (Walk.cons ha (P.drop j)))
    have h := hs Q
    simp only [Q, Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length] at h
    refine Finset.mem_erase.mpr ⟨ha.ne.symm, ?_⟩
    have : j = i ∨ j = i+1 ∨ j = i+2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [S]
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro w hw ha
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    exact (hit ⟨j, hj, ha⟩).elim

variable [Fintype V]

/-- Every vertex has two distinct neighbours off a shortest walk. -/
theorem two_off_shortest (hG : G.IsKConnected 5) (P : G.Walk x y)
    (hs : ∀ Q : G.Walk x y, P.length ≤ Q.length) (v : V) :
    ∃ a b, a ∉ P.support ∧ b ∉ P.support ∧ G.Adj v a ∧ G.Adj v b ∧ a ≠ b := by
  classical
  obtain ⟨T, hv, ht, cover⟩ := shortest_neighbors P hs v
  let S := Finset.univ.filter fun z => z ∉ P.support ∧ G.Adj v z
  have mem (z : V) : z ∈ S ↔ z ∉ P.support ∧ G.Adj v z := by simp [S]
  have h : 5 ≤ (T ∪ S).card := by
    apply le_card_of_nbrs hG (v := v)
    · simp [hv, mem]
    · intro w hw
      by_cases hp : w ∈ P.support
      · exact Finset.mem_union_left _ (cover w hp hw)
      · exact Finset.mem_union_right _ ((mem w).mpr ⟨hp, hw⟩)
  have hb := Finset.card_union_le T S
  obtain ⟨a, ha, b, hbb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  exact ⟨a, b, ((mem a).mp ha).1, ((mem b).mp hbb).1, ((mem a).mp ha).2,
    ((mem b).mp hbb).2, hab⟩

/-- A starting pair for the extremal argument. Its core already has
three vertices, even if the prescribed endpoints are equal or adjacent. -/
theorem initial_pair (hG : G.IsKConnected 5) (x y : V) :
    ∃ (P : G.Walk x y) (B : Set V), P.IsPath ∧ P.toSubgraph.IsInduced ∧
      B ⊆ {w | w ∉ P.support} ∧ 2 < B.ncard ∧ Robust G B := by
  classical
  have hr := isKConnected_rIn hG (T := ∅) (u := x) (v := y) (by simp) (by simp) (by simp)
  obtain ⟨W, -⟩ := exists_walk_of_rIn (by simp) hr
  have ex : ∃ n, ∃ W : G.Walk x y, W.length = n := ⟨_, W, rfl⟩
  obtain ⟨P, hl⟩ := Nat.find_spec ex
  have hs : ∀ Q : G.Walk x y, P.length ≤ Q.length :=
    fun Q => hl.symm ▸ Nat.find_min' ex ⟨Q, rfl⟩
  obtain ⟨a, _, ha, -⟩ := two_off_shortest hG P hs x
  obtain ⟨B, hB, hn, hb⟩ := exists_robust_of_two_neighbors (G := G)
    (A := {w | w ∉ P.support}) ⟨a, ha⟩ (fun z _ => two_off_shortest hG P hs z)
  have conn := support_to_end (A := {w | w ∈ P.support}) P (fun _ h => h) P.start_mem_support
  obtain ⟨Q, hq, hi, hsub⟩ := exists_induced_path (A := {w | w ∈ P.support}) (x := x)
    P.start_mem_support conn
  exact ⟨Q, B, hq, hi, fun w hw h => hB hw (hsub w h), hn, hb⟩

end LovaszPathRemoval
