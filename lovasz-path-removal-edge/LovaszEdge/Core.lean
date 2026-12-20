/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Weight

/-! # A highly connected induced subgraph with a small internal boundary -/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} {U : Set V}

theorem minimal_weight_set [Nonempty V] (G : SimpleGraph V) (q : ℕ) :
    ∃ U : Set V, U.Nonempty ∧ weight G q U ≤ 2 * q ^ 2 ∧
      ∀ W : Set V, W.Nonempty → W.ncard < U.ncard → 2 * q ^ 2 < weight G q W := by
  let p (n : ℕ) := ∃ U : Set V, U.Nonempty ∧ weight G q U ≤ 2 * q ^ 2 ∧ U.ncard = n
  have hp : ∃ n, p n :=
    ⟨_, Set.univ, Set.univ_nonempty, by simp [weight, charge], rfl⟩
  obtain ⟨U, hu, hw, hn⟩ := Nat.find_spec hp
  refine ⟨U, hu, hw, fun W hW hlt => ?_⟩
  exact lt_of_not_ge fun h => (Nat.find_min hp (hn ▸ hlt)) ⟨W, hW, h, rfl⟩

/-- Every component that survives a small cut meets the original set. -/
theorem hull_reaches {T : Finset V} (ht : T.card < q)
    {x : V} (hx : x ∈ hull G q U) (hxt : x ∉ T) :
    ∃ u ∈ U, u ∉ T ∧ RIn G (hull G q U \ (T : Set V)) x u := by
  rcases hx with hu | hv
  · exact ⟨x, hu, hxt, RIn.rfl'⟩
  have hn : ¬nbr G U x ⊆ (T : Set V) := by
    intro h
    have he := Set.ncard_le_ncard h
    rw [Set.ncard_coe_finset] at he
    exact ht.not_ge (le_trans hv he)
  obtain ⟨u, hu, hut⟩ := Set.not_subset.mp hn
  exact ⟨u, hu.1, hut, RIn.single ⟨.inr hv, hxt⟩ ⟨.inl hu.1, hut⟩ hu.2⟩

theorem stable_hull (hw : weight G q U ≤ 2 * q ^ 2)
    (hmin : ∀ W : Set V, W.Nonempty → W.ncard < U.ncard → 2 * q ^ 2 < weight G q W) :
    StableAt G (hull G q U) q := by
  intro T ht x hx hxt y hy hyt
  obtain ⟨u, hu, hut, hxu⟩ := hull_reaches ht hx hxt
  obtain ⟨v, hv, hvt, hyv⟩ := hull_reaches ht hy hyt
  by_contra h
  let L := {w ∈ U | w ∉ T ∧ RIn G (hull G q U \ (T : Set V)) x w}
  let R := {w ∈ U | w ∉ T ∧ ¬RIn G (hull G q U \ (T : Set V)) x w}
  have hl : u ∈ L := ⟨hu, hut, hxu⟩
  have hr : v ∈ R := ⟨hv, hvt, fun h' => h (h'.trans hyv.symm)⟩
  have he := split_weight (G := G) (q := q) (U := U) T x L R (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have h1 := hmin L ⟨u, hl⟩ (Set.ncard_lt_ncard
    ⟨fun _ ha => ha.1, fun hs => hr.2.2 (hs hv).2.2⟩)
  have h2 := hmin R ⟨v, hr⟩ (Set.ncard_lt_ncard
    ⟨fun _ ha => ha.1, fun hs => (hs hu).2.2 hl.2.2⟩)
  have hm : T.card * (2 * q) ≤ 2 * q ^ 2 := by
    rw [pow_two, mul_left_comm 2 q q]
    exact Nat.mul_le_mul_right _ ht.le
  omega

/-- Each heavy outside vertex covers itself. A light one covers its neighbors in U. -/
noncomputable def cover (G : SimpleGraph V) (q : ℕ) (U : Set V) (v : V) : Finset V :=
  if v ∈ U then ∅ else if q ≤ (nbr G U v).ncard then {v} else (nbr G U v).toFinset

theorem cover_card (hq : 0 < q) (v : V) : (cover G q U v).card ≤ charge G q U v := by
  unfold cover charge
  split
  · simp
  · split
    · simp only [Finset.card_singleton]; omega
    · rw [← Set.ncard_eq_toFinset_card']; omega

theorem boundary_hull (hq : 0 < q) :
    (boundary G (hull G q U)).ncard ≤ weight G q U := by
  have hs : boundary G (hull G q U) ⊆ (↑(Finset.univ.biUnion (cover G q U)) : Set V) := by
    rintro v ⟨hv, w, hw, he⟩
    apply Finset.mem_biUnion.mpr
    by_cases hu : v ∈ U
    · have hn : w ∉ U := fun h => hw (.inl h)
      have hm : ¬q ≤ (nbr G U w).ncard := fun h => hw (.inr h)
      refine ⟨w, Finset.mem_univ _, ?_⟩
      rw [cover, ite_eq_right hn, ite_eq_right hm]
      exact Set.mem_toFinset.mpr ⟨hu, he.symm⟩
    · have hqv : q ≤ (nbr G U v).ncard := hv.resolve_left hu
      exact ⟨v, Finset.mem_univ _, by simp [cover, hu, hqv]⟩
  have h := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset] at h
  exact h.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => cover_card hq v))

theorem outside_card (hq : 0 < q) {x : V} (hx : x ∈ U) :
    (nbr G Uᶜ x).ncard ≤ weight G q U := by
  let S := (nbr G Uᶜ x).toFinset
  have h : ∀ v : V, (if v ∈ S then 1 else 0) ≤ charge G q U v := by
    intro v
    split
    · rename_i hv
      have hv' := Set.mem_toFinset.mp hv
      have hm : v ∉ U := hv'.1
      have hn : 0 < (nbr G U v).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx, hv'.2.symm⟩
      simp only [charge, ite_eq_right hm]
      omega
    · exact Nat.zero_le _
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => h v
  rw [← Finset.sum_filter, show Finset.univ.filter (fun v => v ∈ S) = S by ext; simp,
    Finset.sum_const, smul_eq_mul, mul_one] at hs
  rw [Set.ncard_eq_toFinset_card']
  exact hs

theorem large_hull (hq : 0 < q) {x : V} (hx : x ∈ U)
    (hd : 6 * q ^ 2 ≤ (G.neighborSet x).ncard) (hw : weight G q U ≤ 2 * q ^ 2) :
    4 * q ^ 2 < (hull G q U).ncard := by
  have hs : G.neighborSet x ⊆ (U \ {x}) ∪ nbr G Uᶜ x := by
    intro v hv
    have he : G.Adj x v := hv
    by_cases hu : v ∈ U
    · exact .inl ⟨hu, he.ne.symm⟩
    · exact .inr ⟨hu, he⟩
  have ht := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  have h1 := Set.ncard_sdiff_singleton_add_one hx
  have h2 := outside_card (G := G) hq hx
  have h3 := Set.ncard_le_ncard (show U ⊆ hull G q U from fun _ hv => .inl hv)
  omega

/-- Both the degree assumption and the boundary are relative to the ambient graph G. -/
theorem small_boundary_core [Nonempty V] (hq : 0 < q)
    (hd : ∀ v : V, 6 * q ^ 2 ≤ (G.neighborSet v).ncard) :
    ∃ A : Set V, 4 * q ^ 2 < A.ncard ∧ (boundary G A).ncard ≤ 2 * q ^ 2 ∧
      (G.induce A).IsKConnected q := by
  obtain ⟨U, ⟨x, hx⟩, hw, hm⟩ := minimal_weight_set G q
  have hc := large_hull hq hx (hd x) hw
  have h1 : q ≤ q ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right q hq
  exact ⟨_, hc, (boundary_hull hq).trans hw, (stable_hull hw hm).isKConnected (by omega)⟩

end LovaszPathRemoval.Edge
