/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Subtrees of a rooted tree

A rooted tree is given by a well-founded order in which the elements below any given one form a
chain. A subtree is a finite set with a least element, its top, that is convex above it.
-/

@[expose] public section

universe u v

namespace KonigSpecialCases

theorem subtrees {ι : Type u} {T : Type v} [PartialOrder T]
    (hwf : WellFounded ((· < ·) : T → T → Prop))
    (hlin : ∀ x y z : T, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    (h : ι → Set T) (hfin : ∀ i, (h i).Finite) (top : ι → T) (htop : ∀ i, top i ∈ h i)
    (hle : ∀ i, ∀ z ∈ h i, top i ≤ z) (hcv : ∀ i, ∀ z ∈ h i, ∀ x, top i ≤ x → x ≤ z → x ∈ h i) :
    ∃ A : Set T, (∀ i, ∃ v ∈ A, v ∈ h i) ∧
      ∀ v ∈ A, ∃ i, top i = v ∧ ∀ w ∈ h i, w ∈ A → w = v := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, fun i => isEmptyElim i, by simp⟩
  -- `U`: vertices that can be deleted while every hyperedge keeps a witness
  let 𝒮 : Set (Set T) := {U | ∀ i, ∃ j, top j ∉ U ∧ ∀ w ∈ h j, w ∉ U → w ∈ h i}
  obtain ⟨U, -, hU⟩ := zorn_subset_nonempty 𝒮 (by
    intro c hc hch hne
    refine ⟨⋃₀ c, fun i => ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s, hs, hsub⟩ := hch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
      ((hfin i).inter_of_left (⋃₀ c)) Set.inter_subset_right
    obtain ⟨j, hj, hjt⟩ := hc hs i
    refine ⟨j, fun q => hj (hsub ⟨hjt _ (htop j) hj, q⟩), fun w hw hwU => hjt w hw fun q => ?_⟩
    exact hwU (Set.mem_sUnion_of_mem q hs)) ∅ (fun i => ⟨i, by simp, fun w hw _ => hw⟩)
  -- hyperedges with minimal trace
  let Min : ι → Prop := fun j => top j ∉ U ∧ ∀ k, top k ∉ U → (∀ w ∈ h k, w ∉ U → w ∈ h j) →
    ∀ w ∈ h j, w ∉ U → w ∈ h k
  have hmin : ∀ i, ∃ j, Min j ∧ ∀ w ∈ h j, w ∉ U → w ∈ h i := by
    have aux : ∀ n : ℕ, ∀ i, top i ∉ U → (h i \ U).ncard = n →
        ∃ j, Min j ∧ ∀ w ∈ h j, w ∉ U → w ∈ h i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi hn
        by_cases hm : Min i
        · exact ⟨i, hm, fun w hw _ => hw⟩
        · have hm : ∃ k, top k ∉ U ∧ (∀ w ∈ h k, w ∉ U → w ∈ h i) ∧
              ∃ w ∈ h i, w ∉ U ∧ w ∉ h k := by
            by_contra hcon
            push Not at hcon
            exact hm ⟨hi, hcon⟩
          obtain ⟨k, hk, hki, w, hw, hwU, hwk⟩ := hm
          have hlt : (h k \ U).ncard < (h i \ U).ncard := by
            refine Set.ncard_lt_ncard ?_ ((hfin i).subset Set.sdiff_subset)
            refine ⟨fun x hx => ⟨hki x hx.1 hx.2, hx.2⟩, fun q => hwk (q ⟨hw, hwU⟩).1⟩
          obtain ⟨j, hj, hjk⟩ := ih _ (hn ▸ hlt) k hk rfl
          exact ⟨j, hj, fun w hw hwU => hki w (hjk w hw hwU) hwU⟩
    intro i
    obtain ⟨j, hj, hji⟩ := hU.prop i
    obtain ⟨k, hk, hkj⟩ := aux _ j hj rfl
    exact ⟨k, hk, fun w hw hwU => hji w (hkj w hw hwU) hwU⟩
  -- every vertex that is not deleted is the top of one of them
  have hex : ∀ v, ∃ j, v ∉ U → Min j ∧ top j = v := by
    intro v
    by_cases hv : v ∈ U
    · exact ⟨hι.some, fun q => absurd hv q⟩
    · by_contra hcon
      push Not at hcon
      refine hv (hU.le_of_ge (y := insert v U) (fun i => ?_) (Set.subset_insert v U)
        (Set.mem_insert v U))
      obtain ⟨j, hj, hji⟩ := hmin i
      refine ⟨j, fun q => ?_, fun w hw hwU => hji w hw fun q => hwU (Set.mem_insert_of_mem v q)⟩
      rcases q with q | q
      · exact (hcon j).2 hj q
      · exact hj.1 q
  choose k hk using hex
  -- selection from the root downwards
  obtain ⟨M, hM⟩ : ∃ M : T → Prop, ∀ v, M v ↔ v ∉ U ∧ ∀ u, u < v → M u → v ∉ h (k u) :=
    ⟨hwf.fix fun v rec => v ∉ U ∧ ∀ u, ∀ huv : u < v, rec u huv → v ∉ h (k u), fun v => by
      rw [hwf.fix_eq]⟩
  have hMU : ∀ v, M v → v ∉ U := fun v hv => ((hM v).1 hv).1
  refine ⟨{v | M v}, fun i => ?_, fun v hv => ⟨k v, (hk v (hMU v hv)).2, fun w hw hwM => ?_⟩⟩
  · obtain ⟨j, hj, hji⟩ := hmin i
    by_cases hw : M (top j)
    · exact ⟨top j, hw, hji _ (htop j) hj.1⟩
    rw [hM] at hw
    push Not at hw
    obtain ⟨u, hu, hMu, hwu⟩ := hw hj.1
    obtain ⟨hku, htu⟩ := hk u (hMU u hMu)
    have hne : {z | z ∈ h j ∧ z ∉ U ∧ z ∉ h (k u)}.Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hcon
      have : u ∈ h j := hku.2 j hj.1 (fun w hw hwU => by
        by_contra q
        exact hcon w ⟨hw, hwU, q⟩) u (by simpa [htu] using htop (k u)) (hMU u hMu)
      exact not_le_of_gt hu (hle j u this)
    obtain ⟨z, ⟨hzj, hzU, hzu⟩, hzmin⟩ := hwf.has_min _ hne
    refine ⟨z, ?_, hji z hzj hzU⟩
    show M z
    rw [hM]
    refine ⟨hzU, fun u' hu' hMu' hz => ?_⟩
    obtain ⟨-, htu'⟩ := hk u' (hMU u' hMu')
    have hwz := hle j z hzj
    rcases hlin _ _ _ hwz hu'.le with q | q
    · have hu'j : u' ∈ h j := hcv j z hzj u' q hu'.le
      have hu'u : u' ∈ h (k u) := by
        by_contra r
        exact hzmin u' ⟨hu'j, hMU u' hMu', r⟩ hu'
      exact ((hM u').1 hMu').2 u (hu.trans_le q) hMu hu'u
    · have hwu' : top j ∈ h (k u') := hcv _ z hz _ (by rw [htu']; exact q) hwz
      rcases hlin _ _ _ hu.le q with r | r
      · rcases r.eq_or_lt with e | r
        · exact hzu (e ▸ hz)
        · exact ((hM u').1 hMu').2 u r hMu (hcv _ _ hwu _ (by rw [htu]; exact r.le) q)
      · rcases r.eq_or_lt with e | r
        · exact hzu (e ▸ hz)
        · exact ((hM u).1 hMu).2 u' r hMu' (hcv _ _ hwu' _ (by rw [htu']; exact r.le) hu.le)
  · by_contra hne
    have htv := (hk v (hMU v hv)).2
    have : v ≤ w := by simpa [htv] using hle (k v) w hw
    exact ((hM w).1 hwM).2 v (lt_of_le_of_ne this (Ne.symm hne)) hv hw

end KonigSpecialCases
