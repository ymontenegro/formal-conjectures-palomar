/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.SpliceEven

/-!
# Gluing along an odd minimal cut (Lemma 13)

If the vertices outside `Y` are independent and all sets inside the two sides of an odd `Y`-minimal
cut are feasible, the glued pairing is optimal for `Y`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace NashWilliams
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem pairing_single_crossing_equality (G : Graph V E) (p : V → V)
    (hp : Function.Involutive p) (S T : Finset V) (hT : pairCut p T = 1)
    (heq : pairReducedCut G p (S \ T) + pairReducedCut G p (T \ S) - 1 =
      pairReducedCut G p S + cutZ G T)
    (θ : V) (hθ : θ ∈ T) (hpθ : p θ ∉ T) : θ ∈ S ∧ p θ ∉ S := by
  have hQ : cutZ (pairingGraph p) T = 1 := by
    simp [cutZ,pairingGraph_cut_card p hp,hT]
  have heq' : reducedCut G (pairingGraph p) (S \ T) +
      reducedCut G (pairingGraph p) (T \ S) - 1 =
        reducedCut G (pairingGraph p) S + cutZ G T := by
    simpa only [reduced_pairingGraph G p hp] using heq
  have hne : p θ ≠ θ := by intro h; exact hpθ (h.symm ▸ hθ)
  obtain ⟨e,he | he⟩ := pairingGraph_exists_edge p hp hne
  · have h := single_crossing_equality G (pairingGraph p) S T hQ heq' e
        (by simpa only [he.1] using hθ) (by simpa only [he.2] using hpθ)
    simpa only [he.1,he.2] using h
  · have h := single_crossing_equality_general G (pairingGraph p) S T hQ heq' e
        (by simp only [he.1,he.2]; tauto)
    simp only [he.1,he.2] at h
    exact ⟨h.2.mpr hθ, fun hs => hpθ (h.1.mp hs)⟩

/-- Case II of Lemma 13B, for an even demand `f` and the bounds that come from the two contracted
graphs. -/
theorem odd_splice_case_II (G : Graph V E) (p : V → V)
    (hp : Function.Involutive p) (Y S T : Finset V) (f : V → V → ℤ)
    (hT : YMinimal G Y T) (_hodd : Odd (cutZ G T))
    (hpair : pairCut p T = 1)
    (heven : ∀ U, Even (pairReducedCut G p U))
    (hf : ∀ x y, Even (f x y))
    (hlower : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → cutZ G T - 1 ≤ f x y)
    (hind : ∀ e, G.left e ∉ Y → G.right e ∉ Y → G.left e = G.right e)
    (hside : ∀ U : Finset V, (U ⊆ T ∨ U ⊆ Tᶜ) →
      ∀ x ∈ U, ∀ y ∉ U, f x y ≤ pairReducedCut G p U)
    (hmiss : ∀ v ∈ S ∩ T, v ∉ Y)
    (x y : V) (hxY : x ∈ Y) (_hyY : y ∈ Y) (hxS : x ∈ S) (hyS : y ∉ S) :
    f x y ≤ pairReducedCut G p S := by
  by_contra hbad
  have hbad' : pairReducedCut G p S ≤ f x y - 2 := by
    obtain ⟨a,ha⟩ := heven S
    obtain ⟨b,hb⟩ := hf x y
    omega
  obtain ⟨u,hu⟩ := hT.1.1
  obtain ⟨v,hv⟩ := hT.1.2
  obtain ⟨huY,huT⟩ := mem_inter.mp hu
  obtain ⟨hvY,hvT⟩ := mem_sdiff.mp hv
  have huS : u ∉ S := fun h => hmiss u (mem_inter.mpr ⟨h,huT⟩) huY
  have hxT : x ∉ T := fun h => hmiss x (mem_inter.mpr ⟨hxS,h⟩) hxY
  have huv : u ≠ v := by rintro rfl; exact hvT huT
  have hq₁ : f x y ≤ pairReducedCut G p (S \ T) := by
    apply hside (S \ T) (Or.inr (by intro z hz; simpa using (mem_sdiff.mp hz).2))
      x (mem_sdiff.mpr ⟨hxS,hxT⟩) y
    exact fun h => hyS (mem_sdiff.mp h).1
  have hq₂ : cutZ G T - 1 ≤ pairReducedCut G p (T \ S) := by
    apply (hlower u huY v hvY huv).trans
    apply hside (T \ S) (Or.inl sdiff_subset) u (mem_sdiff.mpr ⟨huT,huS⟩) v
    exact fun h => hvT (mem_sdiff.mp h).1
  have hi := reduced_cut_single_crossing G (pairingGraph p) S T
    (by simpa only [pairingGraph_cut_card p hp] using hpair)
  simp only [reduced_pairingGraph G p hp] at hi
  have heq : pairReducedCut G p (S \ T) + pairReducedCut G p (T \ S) - 1 =
      pairReducedCut G p S + cutZ G T := by omega
  have hq₂eq : pairReducedCut G p (T \ S) = cutZ G T - 1 := by omega
  have hpos : 0 < (T.filter fun z => p z ∉ T).card := by
    change 0 < pairCut p T
    omega
  obtain ⟨θ,hθ⟩ := card_pos.mp hpos
  obtain ⟨hθT,hpθT⟩ := mem_filter.mp hθ
  obtain ⟨hθS,hpθS⟩ := pairing_single_crossing_equality G p hp S T hpair heq θ hθT hpθT
  have hθY : θ ∉ Y := hmiss θ (mem_inter.mpr ⟨hθS,hθT⟩)
  have hbetween : between G {θ} ((S ∩ T).erase θ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain h | h := (mem_filter.mp he).2
    · have hl : G.left e = θ := mem_singleton.mp h.1
      have hr := mem_erase.mp h.2
      have hrl := hind e (by simpa [hl] using hθY) (hmiss _ hr.2)
      exact hr.1 (hrl.symm.trans hl)
    · have hr : G.right e = θ := mem_singleton.mp h.1
      have hl := mem_erase.mp h.2
      have hrl := hind e (hmiss _ hl.2) (by simpa [hr] using hθY)
      exact hl.1 (hrl.trans hr)
  have huθ : u ≠ θ := by rintro rfl; exact hθY huY
  have hmin : cutZ G T ≤ cutZ G (T.erase θ) := by
    apply hT.2
    exact ⟨⟨u,mem_inter.mpr ⟨huY,mem_erase.mpr ⟨huθ,huT⟩⟩⟩,
      ⟨v,mem_sdiff.mpr ⟨hvY,fun h => hvT (mem_erase.mp h).2⟩⟩⟩
  have hne : p θ ≠ θ := by intro h; exact hpθT (h.symm ▸ hθT)
  have hmove := move_vertex_reduces_pair_cut G p hp S T θ hθS hθT
    (fun h => hpθT (mem_sdiff.mp h).1) hne hbetween hmin
  have hnew : cutZ G T - 1 ≤ pairReducedCut G p (insert θ (T \ S)) := by
    apply (hlower u huY v hvY huv).trans
    have hsub : insert θ (T \ S) ⊆ T := insert_subset hθT sdiff_subset
    apply hside _ (Or.inl hsub) u (mem_insert_of_mem (mem_sdiff.mpr ⟨huT,huS⟩)) v
    exact fun h => hvT (hsub h)
  omega

/-- Case I of Lemma 13B: the four quadrants meet `Y`. -/
theorem odd_splice_case_I_full (G : Graph V E) (p : V → V)
    (hp : Function.Involutive p) (Y S T : Finset V) (f : V → V → ℤ)
    (heven : Even (pairReducedCut G p S))
    (hf : ∀ a b, Even (f a b)) (hsymm : ∀ a b, f a b = f b a)
    (hlower : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → cutZ G T - 1 ≤ f a b)
    (hside : ∀ U : Finset V, (U ⊆ T ∨ U ⊆ Tᶜ) →
      ∀ a ∈ U, ∀ b ∉ U, f a b ≤ pairReducedCut G p U)
    (hA : ∃ z ∈ S ∩ T, z ∈ Y) (hB : ∃ z ∈ S \ T, z ∈ Y)
    (hC : ∃ z ∈ T \ S, z ∈ Y) (hD : ∃ z ∈ Sᶜ ∩ Tᶜ, z ∈ Y)
    (x y : V) (hxY : x ∈ Y) (hyY : y ∈ Y) (hxS : x ∈ S) (hyS : y ∉ S) :
    f x y ≤ pairReducedCut G p S := by
  have lower (U : Finset V) (hU : U ⊆ T ∨ U ⊆ Tᶜ)
      (hu : ∃ z ∈ U, z ∈ Y) (v : V) (hvY : v ∈ Y) (hvU : v ∉ U) :
      cutZ G T - 1 ≤ pairReducedCut G p U := by
    obtain ⟨u,huU,huY⟩ := hu
    have hne : u ≠ v := by rintro rfl; exact hvU huU
    exact (hlower u huY v hvY hne).trans (hside U hU u huU v hvU)
  have hAT : S ∩ T ⊆ T := inter_subset_right
  have hBT : S \ T ⊆ Tᶜ := by intro z hz; simpa using (mem_sdiff.mp hz).2
  have hCT : T \ S ⊆ T := sdiff_subset
  have hDT : Sᶜ ∩ Tᶜ ⊆ Tᶜ := inter_subset_right
  have ha := lower (S ∩ T) (Or.inl hAT) hA y hyY
    (fun h => hyS (mem_inter.mp h).1)
  have hb := lower (S \ T) (Or.inr hBT) hB y hyY
    (fun h => hyS (mem_sdiff.mp h).1)
  have hc := lower (T \ S) (Or.inl hCT) hC x hxY (by simp [hxS])
  have hd := lower (Sᶜ ∩ Tᶜ) (Or.inr hDT) hD x hxY (by simp [hxS])
  have hleft : f x y + (cutZ G T - 1) ≤
      pairReducedCut G p (S ∩ T) + pairReducedCut G p (S \ T) := by
    by_cases hxT : x ∈ T
    · have h := hside (S ∩ T) (Or.inl hAT) x (by simp [hxS,hxT]) y
        (fun h => hyS (mem_inter.mp h).1)
      omega
    · have h := hside (S \ T) (Or.inr hBT) x (by simp [hxS,hxT]) y
        (fun h => hyS (mem_sdiff.mp h).1)
      omega
  have hright : f x y + (cutZ G T - 1) ≤
      pairReducedCut G p (T \ S) + pairReducedCut G p (Sᶜ ∩ Tᶜ) := by
    by_cases hyT : y ∈ T
    · have h := hside (T \ S) (Or.inl hCT) y (by simp [hyS,hyT]) x (by simp [hxS])
      rw [hsymm y x] at h
      omega
    · have h := hside (Sᶜ ∩ Tᶜ) (Or.inr hDT) y (by simp [hyS,hyT]) x (by simp [hxS])
      rw [hsymm y x] at h
      omega
  have hfour := reduced_cut_four_quadrants G (pairingGraph p) S T
  simp only [reduced_pairingGraph G p hp] at hfour
  obtain ⟨a,ha'⟩ := heven
  obtain ⟨b,hb'⟩ := hf x y
  omega

/-- Lemma 13B: Case I and the four cases in which a quadrant does not meet `Y`, all reduced to Case
II by complements. -/
theorem odd_splice_YOptimal (G : Graph V E) (Y X : Finset V)
    (hmin : YMinimal G Y X) (hodd : Odd (cut G X).card)
    (hind : ∀ e, G.left e ∉ Y → G.right e ∉ Y → G.left e = G.right e)
    {R : V → V} (hR : IsOddPairing G R) (hRX : pairCut R X = 1)
    (hside : ∀ Z : Finset V, (Z ⊆ X ∨ Z ⊆ Xᶜ) → Feasible G R Z) :
    IsYOptimalPairing G Y R := by
  let f : V → V → ℤ := fun a b => (2 * (localConnectivity G a b / 2) : ℕ)
  have hf (a b : V) : Even (f a b) := by
    refine ⟨(localConnectivity G a b / 2 : ℕ), ?_⟩
    dsimp [f]
    omega
  have hsymm (a b : V) : f a b = f b a := by
    dsimp [f]; rw [localConnectivity_symm]
  have hlower : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → cutZ G X - 1 ≤ f a b := by
    intro a ha b hb hab
    exact hmin.rounded_lower hodd ha hb hab
  have hside' : ∀ Z : Finset V, (Z ⊆ X ∨ Z ⊆ Xᶜ) →
      ∀ a ∈ Z, ∀ b ∉ Z, f a b ≤ pairReducedCut G R Z := by
    intro Z hZ a ha b hb
    exact feasible_reduced G R Z (hside Z hZ) ha hb
  have hoddZ : Odd (cutZ G X) := by
    obtain ⟨k,hk⟩ := hodd
    refine ⟨(k : ℤ), ?_⟩
    unfold cutZ
    omega
  have hsideC : ∀ Z : Finset V, (Z ⊆ Xᶜ ∨ Z ⊆ Xᶜᶜ) →
      ∀ a ∈ Z, ∀ b ∉ Z, f a b ≤ pairReducedCut G R Z := by
    intro Z hZ
    exact hside' Z (by simpa only [compl_compl, or_comm] using hZ)
  have hlowerC : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → cutZ G Xᶜ - 1 ≤ f a b := by
    simpa only [cutZ_compl] using hlower
  have hRXC : pairCut R Xᶜ = 1 := by simpa only [pairCut_compl hR.1] using hRX
  have hoddC : Odd (cutZ G Xᶜ) := by simpa only [cutZ_compl] using hoddZ
  refine ⟨hR, ?_⟩
  intro S x hxS hxY y hyS hyY
  have goalInt : f x y ≤ pairReducedCut G R S := by
    by_cases hA : ∃ z ∈ S ∩ X, z ∈ Y
    · by_cases hB : ∃ z ∈ S \ X, z ∈ Y
      · by_cases hC : ∃ z ∈ X \ S, z ∈ Y
        · by_cases hD : ∃ z ∈ Sᶜ ∩ Xᶜ, z ∈ Y
          · exact odd_splice_case_I_full G R hR.1 Y S X f (hR.pairReducedCut_even S)
              hf hsymm hlower hside' hA hB hC hD x y hxY hyY hxS hyS
          · have hmiss : ∀ v ∈ Sᶜ ∩ Xᶜ, v ∉ Y := by
              intro v hv hvY; exact hD ⟨v,hv,hvY⟩
            have h := odd_splice_case_II G R hR.1 Y Sᶜ Xᶜ f hmin.compl hoddC hRXC
              hR.pairReducedCut_even hf hlowerC hind hsideC hmiss y x hyY hxY
              (by simpa using hyS) (by simpa using hxS)
            simpa only [pairReducedCut_compl G hR.1, hsymm y x] using h
        · have hmiss : ∀ v ∈ Sᶜ ∩ X, v ∉ Y := by
            intro v hv hvY
            exact hC ⟨v, by simpa only [mem_inter,mem_compl,mem_sdiff,and_comm] using hv, hvY⟩
          have h := odd_splice_case_II G R hR.1 Y Sᶜ X f hmin hoddZ hRX
            hR.pairReducedCut_even hf hlower hind hside' hmiss y x hyY hxY
            (by simpa using hyS) (by simpa using hxS)
          simpa only [pairReducedCut_compl G hR.1, hsymm y x] using h
      · have hmiss : ∀ v ∈ S ∩ Xᶜ, v ∉ Y := by
          intro v hv hvY
          exact hB ⟨v, by simpa only [mem_inter,mem_compl,mem_sdiff] using hv, hvY⟩
        exact odd_splice_case_II G R hR.1 Y S Xᶜ f hmin.compl hoddC hRXC
          hR.pairReducedCut_even hf hlowerC hind hsideC hmiss x y hxY hyY hxS hyS
    · have hmiss : ∀ v ∈ S ∩ X, v ∉ Y := by
        intro v hv hvY; exact hA ⟨v,hv,hvY⟩
      exact odd_splice_case_II G R hR.1 Y S X f hmin hoddZ hRX
        hR.pairReducedCut_even hf hlower hind hside' hmiss x y hxY hyY hxS hyS
  dsimp [f] at goalInt
  unfold pairReducedCut cutZ at goalInt
  omega

end NashWilliams
