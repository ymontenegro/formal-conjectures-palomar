/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Packing
public import EdgeRanks.Trace

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {H G : SimpleGraph V} {S F J B D C : Set V} {R : Finset (V × V)}
variable {x y v : V} {P Q : G.Walk x y} {k n : ℕ}

def Apart (a b c d : V) : Prop := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

/-- Only links with disjoint pairs of endpoints need to be disjoint to repair
a single fan. The common connector must avoid all requested endpoints. -/
def Repairs (H : SimpleGraph V) (J C : Set V) (R : Finset (V × V)) : Prop :=
  ∃ L : V → V → Set V,
    (∀ a b, (a,b) ∈ R → a ∉ C ∧ b ∉ C ∧ L a b ⊆ J ∧ Join H (L a b) a b) ∧
    ∀ a b c d, (a,b) ∈ R → (c,d) ∈ R → Apart a b c d → Disjoint (L a b) (L c d)

theorem Repairs.subset {R' : Finset (V × V)} (h : Repairs H J C R) (hs : R' ⊆ R) :
    Repairs H J C R' := by
  obtain ⟨L, hl, hd⟩ := h
  exact ⟨L, fun a b h => hl a b (hs h),
    fun a b c d h h' => hd a b c d (hs h) (hs h')⟩

def Entry (H : SimpleGraph V) (J B A : Set V) : Prop :=
  ∀ u ∈ A, ∀ a ∈ J, ∀ W : Set V, Join H (insert a (W \ J)) u a → a ∈ B

theorem entry_side {T : Finset V} {A : Set V} (hd : Side H S T D)
    (ha : Disjoint A D) : Entry H (D ∪ (T : Set V)) (T : Set V) A := by
  intro u hu a hj W hw
  by_contra hn
  have hda := hj.resolve_right hn
  let L := insert a (W \ (D ∪ (T : Set V)))
  have hc : ∀ z ∈ Dᶜ, ∀ w, z ∈ L → w ∈ L → H.Adj z w → w ∈ Dᶜ := by
    intro z hz w hzl _ he hw
    have hzt := (hd.2.2.2 w hw z he.symm).resolve_left hz
    rcases hzl with rfl | hz'
    · exact hz hda
    · exact hz'.2 (.inr hzt)
  exact RIn.closed Dᶜ hc (Set.disjoint_left.mp ha hu) hw.2.2 hda

/-- The passenger sets of a fan are disjoint outside its center. Each branch
that meets J contributes one ordered pair, including a singleton visit. -/
theorem plan_fan [Fintype V] (hv : v ∉ J) (hs : v ∉ S)
    (ha : Entry (G.deleteEdges P.edgeSet) J B ((G.deleteEdges P.edgeSet).neighborSet v))
    (hb : Entry (G.deleteEdges P.edgeSet) J B S)
    (hr : HasRank (G.deleteEdges P.edgeSet) S v n) :
    ∃ R : Finset (V × V), R.card ≤ n ∧ (∀ z ∈ R, z.1 ∈ B ∧ z.2 ∈ B) ∧
      ∀ (Q : G.Walk x y) (C D : Set V), Detour P Q C D → C ⊆ J →
        Repairs (G.deleteEdges Q.edgeSet) J C R → HasRank (G.deleteEdges Q.edgeSet) S v n := by
  let H := G.deleteEdges P.edgeSet
  obtain ⟨W, hdis, hw⟩ := (fan_iff hs).mp hr
  choose u hu w hs' hj using fun i => (hw i).2
  choose a b ht using fun i => trace (hj i) J
  let I := Finset.univ.filter fun i => ¬ Join H (W i \ J) (u i) (w i)
  have active (i) (h : i ∈ I) := (ht i).resolve_left (Finset.mem_filter.mp h).2
  let R := I.image fun i => (a i, b i)
  have hin (i) (h : i ∈ I) : (a i,b i) ∈ R := Finset.mem_image.mpr ⟨i,h,rfl⟩
  refine ⟨R, Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp)), ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha', hb', h1, h2⟩ := active i hi
    exact ⟨ha _ (hu i) _ ha'.2 _ h1, hb _ (hs' i) _ hb'.2 _ h2⟩
  intro Q C D hd hc hrep
  obtain ⟨L, hl, hsep⟩ := hrep
  let E (i) := if i ∈ I then L (a i) (b i) else ∅
  have esub (i) : E i ⊆ J := by
    unfold E
    split
    · rename_i hh
      exact (hl _ _ (hin i hh)).2.2.1
    · exact Set.empty_subset _
  have edis : Separated E := by
    intro i j hne
    unfold E
    split <;> split
    · rename_i hi hj'
      obtain ⟨ai, bi, _⟩ := active i hi
      obtain ⟨aj, bj, _⟩ := active j hj'
      have hne' {p q : V} (hp : p ∈ W i) (hq : q ∈ W j) : p ≠ q :=
        fun e => Set.disjoint_left.mp (hdis i j hne) hp (e.symm ▸ hq)
      exact hsep _ _ _ _ (hin i hi) (hin j hj')
        ⟨hne' ai.1 aj.1,hne' ai.1 bj.1,hne' bi.1 aj.1,hne' bi.1 bj.1⟩
    all_goals simp
  apply Bundle.hasRank
  refine ⟨_, combine_separated hdis edis esub, fun i => ⟨?_, u i, ?_, w i, hs' i, ?_⟩⟩
  · rintro z (hz|hz)
    · exact (hw i).1 hz.1
    · exact fun he => hv (he ▸ esub i hz)
  · have huc : u i ∉ C := by
      intro he
      have hju := hc he
      have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h.1.2 hju⟩
      have hue := (active i hi).2.2.1.1
      rcases hue with h | h
      · exact (hl _ _ (hin i hi)).1 (h ▸ he)
      · exact h.2 hju
    exact hd.kept (fun h => hv (hc h)) huc (hu i)
  · unfold E
    split
    · rename_i hi
      obtain ⟨_, _, h1, h2⟩ := active i hi
      obtain ⟨hac, hbc, _, hh⟩ := hl _ _ (hin i hi)
      exact repair hd hc h1 h2 hac hbc hh
    · rename_i hi
      have h : Join H (W i \ J) (u i) (w i) := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      exact (h.keep hd (fun _ h h' => h.2 (hc h'))).weaken Set.subset_union_left

end LovaszPathRemoval.Edge
