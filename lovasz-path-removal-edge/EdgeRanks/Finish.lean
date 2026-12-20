/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Terminals

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D S : Set V} {T : Finset V}
variable {x y : V} {P : G.Walk x y} {k : ℕ}

/-- Instantiate the route requests inside the second core and improve
one vertex on the weak side without lowering the higher ranks. -/
theorem forbid_minimum (hg : G.IsKConnected (threshold k))
    (hp : Best P S k) (hm : T.card < k)
    (hd : MaxSide (G.deleteEdges P.edgeSet) S T D)
    (hl : ∀ z, T.card ≤ rank (G.deleteEdges P.edgeSet) S k z)
    (heq : ∀ z ∈ D, rank (G.deleteEdges P.edgeSet) S k z = T.card) : False := by
  have hk : 0 < k := by omega
  obtain ⟨A, ha, hb, hh⟩ := side_core hg hp.path hd.1.1 hd.1.2.2.2 (room_core hk).1 (room_side hm)
  let F := Subtype.val '' A
  have hf : F ⊆ D := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have hfn : 4 * (width k) ^ 2 < F.ncard := by
    unfold F
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact ha
  have hn : T.card ≤ F.ncard := by
    have h := (room_contact hm (le_refl (width k))).1
    omega
  obtain ⟨f, L, hacc⟩ := access_of_threads (hd.1.to_inside hl hf hn)
  let X := T.image f
  have hX (i) (hi : i ∈ T) : f i ∈ X := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have hXF : (X : Set V) ⊆ F := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hacc.tip i hi
  have ht : ∀ z ∈ T, z ∉ F := fun _ hz he => hd.1.2.2.1 (hf he) hz
  obtain ⟨Y, hy, hyf, hrepair⟩ := cut_requests P S F k T ht
  let E := protectedSet X Y
  have hx : X.card ≤ T.card := Finset.card_image_le
  have hXE (i) (hi : i ∈ T) : f i ∈ E := Finset.mem_union.mpr (.inl (hX i hi))
  obtain ⟨hes, hef⟩ := protected_bounds hx hy hXF hyf
  have hout : 2 * k < Dᶜ.ncard :=
    hp.size.trans_le (Set.ncard_le_ncard (show S ⊆ Dᶜ from
      fun _ hs => Set.disjoint_left.mp hd.1.2.1.symm hs))
  obtain ⟨i,j,b,c,hvis,hcontact,hbi,hbj⟩ :=
    contacts_on_side hg hd.1.2.2.1 hm hout hd.1.2.2.2 ha hb (hef.trans hf)
      (by rw [Set.ncard_coe_finset]; exact hes)
  obtain ⟨hbf, hbn, hcd, hct, hedge⟩ := hcontact
  have hbe : b ∉ E := fun h => hbn (.inr h)
  have hbc : G.Adj b c := (SimpleGraph.mem_edgeSet G).mp (P.edgeSet_subset_edgeSet hedge)
  obtain ⟨v,hvf,hve,hvi,hvj,hvb⟩ := fresh_center hm hfn hes (P.getVert i) (P.getVert j) b
  let U := insert v (insert b E)
  let R := jobs X Y v b
  have hu : (U : Set V) ⊆ F := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hvf
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hbf
    · exact hef hw
  have heu : (E : Set V) ⊆ (U : Set V) :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hbu : b ∈ U := by simp [U]
  have hiu : P.getVert i ∉ U := by
    have hi : P.getVert i ∉ E := hvis.2.2.1.2
    simp [U,hvi.symm,hbi.symm,hi]
  have hju : P.getVert j ∉ U := by
    have hj : P.getVert j ∉ E := hvis.2.2.2.1.2
    simp [U,hvj.symm,hbj.symm,hj]
  let g : A → V := fun z => z.val.val
  have hginj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hgr : Set.range g = F := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
  obtain ⟨Q,C,M,hq,hcf,hbq,hnet⟩ := realize hh hginj (fun _ _ h => h) hgr hp.induced hvis U R
    hu heu hiu hju (job_ends v b) (job_count hm hx hy v b) hbu hbe hbc
  have hcut := hrepair Q C _ hq hcf (hnet.repairs.subset (job_fans _ _))
  exact improve hp hm hd heq hq hcf hf hacc hnet (fun z hz => heu (hXE z hz))
    (fun z hz w hw => job_pairs (hX _ hz) (hX _ hw) _ _) hcut hbf hbu
    (fun z hz e => hbe (e ▸ hXE z hz)) hcd hct hbq hvf
    (fun z hz e => hve (e ▸ hXE z hz)) hvb.symm (Finset.mem_insert_self _ _)
    (fun z hz => job_star (hX _ hz) _ _)

theorem best_connected (hg : G.IsKConnected (threshold k)) (hp : Best P S k) :
    (G.deleteEdges P.edgeSet).IsKConnected k := by
  apply hp.toCandidate.done
  let r := rank (G.deleteEdges P.edgeSet) S k
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ r ⟨x,Finset.mem_univ _⟩
  have hm (z) : r v ≤ r z := hv z (Finset.mem_univ _)
  intro w
  by_contra! hn
  have hlt : r v < k := (hm w).trans_lt hn
  obtain ⟨Z,A,hz,hmax,hA⟩ := maximal_side (show rank (G.deleteEdges P.edgeSet) S k v = r v from rfl)
    hlt hm
  exact forbid_minimum hg hp (hz.trans_lt hlt) hmax (fun z => hz.le.trans (hm z))
    (fun z ha => (hA z ha).trans hz.symm)

theorem edge_path (hg : G.IsKConnected (threshold k)) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.deleteEdges P.edgeSet) k := by
  by_cases hk : k = 0
  · subst k
    exact zero hg (by decide) x y
  obtain ⟨P, S, hp⟩ := choose_best hg (Nat.pos_of_ne_zero hk) x y
  exact ⟨P, hp.path, hp.induced, best_connected hg hp⟩

end LovaszPathRemoval.Edge
