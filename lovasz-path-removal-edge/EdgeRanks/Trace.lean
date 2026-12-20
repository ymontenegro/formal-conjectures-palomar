/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Bundles
public import LovaszEdge.Detour

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {H G : SimpleGraph V} {W J K L D C : Set V}
variable {x y a b u v : V} {P Q : G.Walk x y}

/-- Either stay outside J or record the two extremal visits. They may coincide. -/
def Trace (H : SimpleGraph V) (W J : Set V) (u v a b : V) : Prop :=
  Join H (W \ J) u v ∨ (a ∈ W ∩ J ∧ b ∈ W ∩ J ∧
    Join H (insert a (W \ J)) u a ∧ Join H (insert b (W \ J)) v b)

theorem first_visit (h : Join H W u v) (hv : v ∈ J) :
    ∃ a ∈ W ∩ J, Join H (insert a (W \ J)) u a := by
  by_contra hn
  have hu : u ∉ J := fun he =>
    hn ⟨u, ⟨h.1, he⟩, Set.mem_insert _ _, Set.mem_insert _ _, RIn.rfl'⟩
  let A := W \ J
  let B := {w ∈ A | RIn H A u w}
  have hua : u ∈ A := ⟨h.1, hu⟩
  have hcl : ∀ p ∈ B, ∀ q, p ∈ W → q ∈ W → H.Adj p q → q ∈ B := by
    intro p hp q _ hq he
    have hnj : q ∉ J := by
      intro hj
      have hs : A ⊆ insert q A := Set.subset_insert _ _
      exact hn ⟨q, ⟨hq,hj⟩, hs hua, Set.mem_insert _ _,
        (hp.2.mono hs).tail (hs hp.1) (Set.mem_insert _ _) he⟩
    exact ⟨⟨hq, hnj⟩, hp.2.tail hp.1 ⟨hq, hnj⟩ he⟩
  exact (RIn.closed B hcl (show u ∈ B from ⟨hua, RIn.rfl'⟩) h.2.2).1.2 hv

theorem trace (h : Join H W u v) (J : Set V) : ∃ a b, Trace H W J u v a b := by
  by_cases hex : ∃ z ∈ J, RIn H W u z
  · obtain ⟨z, hz, hr⟩ := hex
    have hzw := hr.mem_of_mem h.1
    obtain ⟨a, ha, ha'⟩ := first_visit (show Join H W u z from ⟨h.1,hzw,hr⟩) hz
    obtain ⟨b, hb, hb'⟩ := first_visit
      (show Join H W v z from ⟨h.2.1,hzw,h.2.2.symm.trans hr⟩) hz
    exact ⟨a,b,.inr ⟨ha,hb,ha',hb'⟩⟩
  · have he (z) (hr : RIn H W u z) : z ∈ W \ J :=
      ⟨hr.mem_of_mem h.1, fun hj => hex ⟨z,hj,hr⟩⟩
    exact ⟨u,v,.inl ⟨he u RIn.rfl', he v h.2.2, h.2.2.mono_of he⟩⟩

theorem Join.keep (h : Join (G.deleteEdges P.edgeSet) W u v) (hd : Detour P Q C D)
    (hs : ∀ z ∈ W, z ∉ C) : Join (G.deleteEdges Q.edgeSet) W u v :=
  ⟨h.1, h.2.1, transfer (Set.Subset.refl W)
    (fun a ha b hb => hd.kept (hs a ha) (hs b hb)) h.2.2⟩

/-- Reconnect a trace in the new graph. The outside portions use old edges
and the new middle part lies inside J. -/
theorem repair (hd : Detour P Q C D) (hc : C ⊆ J)
    (ha : Join (G.deleteEdges P.edgeSet) (insert a (W \ J)) u a)
    (hb : Join (G.deleteEdges P.edgeSet) (insert b (W \ J)) v b)
    (hac : a ∉ C) (hbc : b ∉ C) (hl : Join (G.deleteEdges Q.edgeSet) L a b) :
    Join (G.deleteEdges Q.edgeSet) ((W \ J) ∪ L) u v := by
  have left := ha.keep hd (by rintro z (rfl|h); exact hac; exact fun h' => h.2 (hc h'))
  have right := hb.keep hd (by rintro z (rfl|h); exact hbc; exact fun h' => h.2 (hc h'))
  have h1 := left.weaken (U := (W \ J) ∪ L) (Set.insert_subset (.inr hl.1) (Set.subset_union_left (t := L)))
  have h2 := right.weaken (U := (W \ J) ∪ L) (Set.insert_subset (.inr hl.2.1) (Set.subset_union_left (t := L)))
  exact ⟨h1.1, h2.1, h1.2.2.trans ((hl.2.2.mono Set.subset_union_right).trans h2.2.2.symm)⟩

theorem combine_separated {ι : Type*} {B E : ι → Set V} (h : Separated B)
    (he : Separated E) (hs : ∀ i, E i ⊆ J) :
    Separated fun i => (B i \ J) ∪ E i := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z (hi|hi) (hj|hj)
  · exact Set.disjoint_left.mp (h i j hij) hi.1 hj.1
  · exact hi.2 (hs j hj)
  · exact hj.2 (hs i hi)
  · exact Set.disjoint_left.mp (he i j hij) hi hj

end LovaszPathRemoval.Edge
