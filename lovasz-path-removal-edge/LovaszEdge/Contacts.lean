/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Bounds

/-! # Three disjoint path edges leaving the interior of a core -/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {P : G.Walk x y}
variable {D F R : Set V} {T : Finset V} {m k : ℕ}

def Contact (P : G.Walk x y) (D : Set V) (T : Finset V) (F R : Set V) (a b : V) : Prop :=
  a ∈ F ∧ a ∉ R ∧ b ∉ D ∧ b ∉ T ∧ s(a, b) ∈ P.edgeSet

/-- Remove the forbidden vertices and the endpoints already used. A surviving
vertex of F cannot reach the far side without using another path edge. -/
theorem fresh_contact (hg : G.IsKConnected m)
    (hd : D ⊆ (T : Set V)ᶜ)
    (hc : ∀ v ∈ D, ∀ w, (G.deleteEdges P.edgeSet).Adj v w → w ∈ D ∨ w ∈ T)
    (hf : F ⊆ D) (hr : R ⊆ D)
    (hi : ∀ a ∈ F, a ∉ R → ∀ b ∈ D, G.Adj a b → b ∈ F)
    (hsize : R.ncard + 2 < F.ncard) (hout : T.card + 2 < Dᶜ.ncard)
    (hcost : R.ncard + T.card + 4 < m)
    {U Z : Set V} (hu : U ⊆ D) (hz : Z ⊆ Dᶜ) (huc : U.ncard ≤ 2) (hzc : Z.ncard ≤ 2) :
    ∃ a b, Contact P D T F R a b ∧ a ∉ U ∧ b ∉ Z := by
  let L := R ∪ U
  let B := (T : Set V) ∪ Z
  have hl : L.ncard ≤ R.ncard + 2 := (Set.ncard_union_le _ _).trans (by omega)
  have hb : B.ncard ≤ T.card + 2 := (Set.ncard_union_le _ _).trans
    (by rw [Set.ncard_coe_finset]; omega)
  have hl' : L ⊆ D := Set.union_subset hr hu
  have hb' : B ⊆ Dᶜ := Set.union_subset (fun v hv h => hd h hv) hz
  obtain ⟨u, huf, hul⟩ := Set.not_subset.mp
    (show ¬F ⊆ L from fun he => (hl.trans_lt hsize).not_ge (Set.ncard_le_ncard he))
  obtain ⟨v, hvd, hvb⟩ := Set.not_subset.mp
    (show ¬Dᶜ ⊆ B from fun he => (hb.trans_lt hout).not_ge (Set.ncard_le_ncard he))
  let S := (L ∪ B).toFinset
  have hs : S.card < m := by
    unfold S
    rw [← Set.ncard_eq_toFinset_card']
    have := Set.ncard_union_le L B
    omega
  have hsu : u ∉ S := fun h =>
    (Set.mem_toFinset.mp h).elim hul (fun he => hb' he (hf huf))
  have hsv : v ∉ S := fun h =>
    (Set.mem_toFinset.mp h).elim (fun he => hvd (hl' he)) hvb
  have hw := isKConnected_rIn hg hs hsu hsv
  by_contra hn
  apply hvd
  apply hf
  refine RIn.closed F (fun a ha b has hbs hab => ?_) huf hw
  have hal : a ∉ L := fun h => has (Set.mem_toFinset.mpr (.inl h))
  have hbb : b ∉ B := fun h => hbs (Set.mem_toFinset.mpr (.inr h))
  have har : a ∉ R := fun h => hal (.inl h)
  have hbt : b ∉ T := fun h => hbb (.inl h)
  by_cases hbd : b ∈ D
  · exact hi a ha har b hbd hab
  · have he : s(a, b) ∈ P.edgeSet := by
      by_contra hn'
      exact (hc a (hf ha) b (deleteEdges_adj.mpr ⟨hab, hn'⟩)).elim hbd hbt
    exact (hn ⟨a, b, ⟨ha, har, hbd, hbt, he⟩, fun h => hal (.inr h),
      fun h => hbb (.inr h)⟩).elim

omit [Fintype V] in
theorem three_of_fresh (hf : F ⊆ D)
    (fresh : ∀ {U Z : Set V}, U ⊆ D → Z ⊆ Dᶜ → U.ncard ≤ 2 → Z.ncard ≤ 2 →
      ∃ a b, Contact P D T F R a b ∧ a ∉ U ∧ b ∉ Z) :
    ∃ a b c d e f, Contact P D T F R a b ∧ Contact P D T F R c d ∧ Contact P D T F R e f ∧
      c ≠ a ∧ d ≠ b ∧ e ≠ a ∧ e ≠ c ∧ f ≠ b ∧ f ≠ d := by
  obtain ⟨a, b, h1, _, _⟩ := fresh (Set.empty_subset _) (Set.empty_subset _) (by simp) (by simp)
  obtain ⟨c, d, h2, hc, hd⟩ := fresh (Set.singleton_subset_iff.mpr (hf h1.1))
    ((Set.singleton_subset_iff (a := b)).mpr h1.2.2.1) (by simp) (by simp)
  have hU : ({a,c} : Set V) ⊆ D := Set.insert_subset (hf h1.1) (Set.singleton_subset_iff.mpr (hf h2.1))
  have hZ : ({b,d} : Set V) ⊆ Dᶜ :=
    Set.insert_subset h1.2.2.1 (Set.singleton_subset_iff.mpr h2.2.2.1)
  obtain ⟨e, f, h3, he, hf'⟩ := fresh hU hZ ((Set.ncard_insert_le _ _).trans (by simp))
    ((Set.ncard_insert_le _ _).trans (by simp))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he hf'
  exact ⟨a, b, c, d, e, f, h1, h2, h3, hc, hd, he.1, he.2, hf'.1, hf'.2⟩

end LovaszPathRemoval.Edge
