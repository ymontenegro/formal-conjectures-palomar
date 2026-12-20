/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.High

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {D F C U : Set V} {T : Finset V}
variable {x y b c : V} {P Q : G.Walk x y} {L : V → Set V} {f : V → V}

/-- Disjoint paths from the cut to F, stopped at their first vertex in F. -/
structure Access (H : SimpleGraph V) (D F : Set V) (T : Finset V)
    (f : V → V) (L : V → Set V) : Prop where
  tip : ∀ z ∈ T, f z ∈ F
  loc : ∀ z ∈ T, L z ⊆ insert z D
  ends : ∀ z ∈ T, ∀ w ∈ L z, w ∈ F → w = f z
  join : ∀ z ∈ T, Join H (L z) z (f z)
  sep : ∀ z ∈ T, ∀ w ∈ T, z ≠ w → Disjoint (L z) (L w)

theorem access_of_threads (ht : Threads H (D ∪ (T : Set V)) (T : Set V) F) :
    ∃ f L, Access H D F T f L := by
  obtain ⟨A, hsep, ha⟩ := ht
  have key (z : V) : ∃ (a : V) (W : Set V), z ∈ T →
      a ∈ F ∧ W ⊆ insert z D ∧ (∀ w ∈ W, w ∈ F → w = a) ∧
        Join H W z a ∧ ∀ h : z ∈ T, W ⊆ A ⟨z,h⟩ := by
    by_cases hz : z ∈ T
    · let i : ↥(T : Set V) := ⟨z,hz⟩
      obtain ⟨hi, u, hu, hp⟩ := ha i
      obtain ⟨a, h1, hj⟩ := first_visit hp hu
      have hsub : insert a (A i \ F) ⊆ A i :=
        Set.insert_subset h1.1 Set.sdiff_subset
      refine ⟨a, _, fun _ => ⟨h1.2, ?_, ?_, hj, fun _ => hsub⟩⟩
      · intro v hv
        rcases hi (hsub hv) with hd | hT
        · exact .inr hd
        left
        by_contra hn
        let j : ↥(T : Set V) := ⟨v,hT⟩
        obtain ⟨_, _, _, hq⟩ := ha j
        exact Set.disjoint_left.mp (hsep j i (fun e => hn (congrArg Subtype.val e)))
          hq.1 (hsub hv)
      · rintro v (rfl|hv) h
        · rfl
        · exact (hv.2 h).elim
    · exact ⟨z, ∅, fun h => (hz h).elim⟩
  choose f L hh using key
  refine ⟨f, L, fun z hz => (hh z hz).1, fun z hz => (hh z hz).2.1,
    fun z hz => (hh z hz).2.2.1, fun z hz => (hh z hz).2.2.2.1, ?_⟩
  intro z hz w hw hne
  exact (hsep ⟨z,hz⟩ ⟨w,hw⟩ (fun e => hne (congrArg Subtype.val e))).mono
    ((hh z hz).2.2.2.2 hz) ((hh w hw).2.2.2.2 hw)

theorem Access.inj (h : Access H D F T f L) {z w : V} (hz : z ∈ T) (hw : w ∈ T)
    (hne : z ≠ w) : f z ≠ f w := by
  intro he
  exact Set.disjoint_left.mp (h.sep z hz w hw hne) (h.join z hz).2.1 (he.symm ▸ (h.join w hw).2.1)

theorem Access.keep (h : Access (G.deleteEdges P.edgeSet) D F T f L)
    (hd : Detour P Q C U) (hc : C ⊆ F) (havoid : ∀ z ∈ T, f z ∉ C) :
    Access (G.deleteEdges Q.edgeSet) D F T f L := by
  refine ⟨h.tip, h.loc, h.ends, ?_, h.sep⟩
  intro z hz
  exact (h.join z hz).keep hd fun w hw he => havoid z hz (h.ends z hz _ hw (hc he) ▸ he)

/-- Add the recovered edge as a one-edge route for the extra start c. -/
theorem Access.extend (h : Access H D F T f L) (hf : F ⊆ D)
    (hb : b ∈ F) (hc : c ∉ D) (hct : c ∉ T)
    (hnew : ∀ z ∈ T, f z ≠ b) (he : H.Adj b c) :
    Access H D F (insert c T) (fun z => if z = c then b else f z)
      (fun z => if z = c then {c,b} else L z) := by
  have hn (z) (hz : z ∈ T) : z ≠ c := fun e => hct (e ▸ hz)
  have hsep (z) (hz : z ∈ T) : Disjoint ({c,b} : Set V) (L z) := by
    apply Set.disjoint_left.mpr
    rintro w (rfl|hw) hm
    · exact (h.loc _ hz hm).elim (fun e => hn z hz e.symm) hc
    · have hh : w = b := hw
      subst w
      exact hnew z hz (h.ends _ hz _ hm hb).symm
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simpa using hb
    · simpa [hn z hz] using h.tip z hz
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp only
      exact Set.insert_subset (Set.mem_insert _ _) (Set.singleton_subset_iff.mpr (.inr (hf hb)))
    · simpa [hn z hz] using h.loc z hz
  · intro z hz w hw hwf
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp at hw ⊢
      exact hw.resolve_left fun e => hc (e ▸ hf hwf)
    · rw [ite_eq_right (hn z hz)] at hw ⊢
      exact h.ends z hz w hw hwf
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp only
      exact ⟨by simp, by simp, RIn.single (by simp) (by simp) he.symm⟩
    · simpa [hn z hz] using h.join z hz
  · intro z hz w hw hne
    rcases Finset.mem_insert.mp hz with rfl|hzT
    · have hw' := (Finset.mem_insert.mp hw).resolve_left (Ne.symm hne)
      simpa [Ne.symm hne] using hsep w hw'
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simpa [hne] using (hsep z hzT).symm
    · simpa [hn z hzT, hn w hw] using h.sep z hzT w hw hne

end LovaszPathRemoval.Edge
