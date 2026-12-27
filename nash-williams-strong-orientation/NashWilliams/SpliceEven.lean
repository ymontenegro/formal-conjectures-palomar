/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.CriticalCuts
public import NashWilliams.PairingGraph

/-!
# Gluing along an even critical cut (Lemma 8)

If all sets inside the two sides of an even critical cut are feasible, all sets are feasible.
-/

@[expose] public section

namespace NashWilliams
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem reduced_pairingGraph (G : Graph V E) (p : V → V)
    (hp : Function.Involutive p) (S : Finset V) :
    reducedCut G (pairingGraph p) S = pairReducedCut G p S := by
  simp only [reducedCut, pairReducedCut, cutZ, pairingGraph_cut_card p hp]

theorem even_splice_optimal (G : Graph V E) (X : Finset V) {x y : V}
    (hx : x ∈ X) (hy : y ∉ X) (hcrit : (cut G X).card = localConnectivity G x y)
    (heven : Even (cut G X).card) {R : V → V} (hR : IsOddPairing G R)
    (hRX : pairCut R X = 0)
    (hside : ∀ Z : Finset V, (Z ⊆ X ∨ Z ⊆ Xᶜ) → Feasible G R Z) :
    IsOptimalPairing G R := by
  let f := fun x y => 2 * (localConnectivity G x y / 2)
  have hf (a b : V) : f a b = f b a := by
    dsimp [f]; rw [localConnectivity_symm]
  have hcritical : demand f X = (cut G X).card := by
    apply le_antisymm
    · rw [demand_le_iff]
      intro a ha b hb
      have h := localConnectivity_le_cut G X ha hb
      dsimp [f]
      omega
    · have h := le_demand f hx hy
      change 2 * (localConnectivity G x y / 2) ≤ demand f X at h
      obtain ⟨n,hn⟩ := heven
      omega
  have hQ : cutZ (pairingGraph R) X = 0 := by
    simp only [cutZ, pairingGraph_cut_card R hR.1, hRX, Nat.cast_zero]
  have side (Z : Finset V) (hz : Z ⊆ X ∨ Z ⊆ Xᶜ) :
      (demand f Z : ℤ) ≤ pairReducedCut G R Z :=
    feasible_demand_reduced G R Z (hside Z hz)
  refine ⟨hR, ?_⟩
  intro S
  have h₁ := reduced_cut_two_quadrants G (pairingGraph R) S X
  have h₂ := reduced_cut_two_quadrants G (pairingGraph R) S Xᶜ
  have hSX : S \ Xᶜ = S ∩ X := by ext z; simp
  have hXS : Xᶜ \ S = (S ∪ X)ᶜ := by ext z; simp; tauto
  simp only [reduced_pairingGraph G R hR.1, hQ, add_zero] at h₁
  simp only [reduced_pairingGraph G R hR.1, cutZ_compl, hQ, add_zero,
    hSX, hXS] at h₂
  have ha := side (S ∩ X) (Or.inl inter_subset_right)
  have hb := side (S \ X) (Or.inr (by intro z hz; simpa using (mem_sdiff.mp hz).2))
  have hc := side (X \ S) (Or.inl sdiff_subset)
  have hd := side (S ∪ X)ᶜ (Or.inr (by intro z hz; simp only [mem_compl, mem_union] at hz ⊢; tauto))
  rw [demand_compl f hf] at hd
  have hbound : (demand f S : ℤ) ≤ pairReducedCut G R S := by
    rcases demand_skew_supermodular f hf S X with hh | hh
    · have hh' : (demand f S : ℤ) + demand f X ≤
          (demand f (S ∩ X) : ℤ) + demand f (S ∪ X) := by exact_mod_cast hh
      rw [hcritical] at hh'
      unfold cutZ at h₂
      omega
    · have hh' : (demand f S : ℤ) + demand f X ≤
          (demand f (S \ X) : ℤ) + demand f (X \ S) := by exact_mod_cast hh
      rw [hcritical] at hh'
      unfold cutZ at h₁
      omega
  intro a ha b hb
  have hab : (f a b : ℤ) ≤ (demand f S : ℤ) := by
    exact_mod_cast le_demand f ha hb
  change ((2 * (localConnectivity G a b / 2) : ℕ) : ℤ) ≤ (demand f S : ℤ) at hab
  unfold pairReducedCut cutZ at hbound
  omega

end NashWilliams
