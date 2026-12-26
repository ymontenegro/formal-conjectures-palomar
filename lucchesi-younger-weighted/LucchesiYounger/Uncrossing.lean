/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LucchesiYounger.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

/-!
# Uncrossing

Among the families of shores with the same indices and the same load at every arc, one that
maximizes the sum of the squares of the cardinalities is cross-free.
-/

@[expose] public section

namespace LucchesiYounger

variable {V A ι : Type*} [Fintype V] [Fintype A] [Fintype ι]
  {tail head : A → V}

open scoped BigOperators

omit [Fintype V] in
open Classical in
/-- Replacing `X, Y` by `X ∩ Y, X ∪ Y` does not change the load at any arc. -/
theorem indicator_uncross {X Y : Set V}
    (hX : ∀ a, head a ∈ X → tail a ∈ X)
    (hY : ∀ a, head a ∈ Y → tail a ∈ Y) (a : A) :
    (if a ∈ cut tail head (X ∩ Y) then 1 else 0) +
        (if a ∈ cut tail head (X ∪ Y) then 1 else 0) =
      (if a ∈ cut tail head X then 1 else 0) +
        (if a ∈ cut tail head Y then 1 else 0) := by
  simp only [mem_cut, Set.mem_inter_iff, Set.mem_union]
  have hx := hX a
  have hy := hY a
  by_cases htX : tail a ∈ X <;> by_cases hhX : head a ∈ X <;>
    by_cases htY : tail a ∈ Y <;> by_cases hhY : head a ∈ Y <;> simp_all

open Classical in
/-- The sum of the squares increases by `2 |X \ Y| |Y \ X|`. -/
theorem potential_increment (X Y : Set V) :
    (X ∩ Y).toFinset.card ^ 2 + (X ∪ Y).toFinset.card ^ 2 =
      X.toFinset.card ^ 2 + Y.toFinset.card ^ 2 +
        2 * (X \ Y).toFinset.card * (Y \ X).toFinset.card := by
  have h₁ := Finset.card_sdiff_add_card_inter X.toFinset Y.toFinset
  have h₂ := Finset.card_sdiff_add_card_inter Y.toFinset X.toFinset
  have h₃ := Finset.card_union_add_card_inter X.toFinset Y.toFinset
  simp only [← Set.toFinset_inter, ← Set.toFinset_union, ← Set.toFinset_sdiff,
    Set.inter_comm Y X] at h₁ h₂ h₃
  nlinarith

open Classical in
noncomputable def potential (F : ι → Set V) : ℕ := ∑ i, (F i).toFinset.card ^ 2

/-- Two sums whose terms differ at most at `i` and `j`. -/
private theorem sum_two (f g : ι → ℕ) (i j : ι) (hij : i ≠ j)
    (hfg : ∀ x, x ≠ i → x ≠ j → f x = g x) :
    (∑ x, g x) + f i + f j = (∑ x, f x) + g i + g j := by
  classical
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  have hf₁ := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hg₁ := Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)
  have hf₂ := Finset.sum_erase_add (Finset.univ.erase i) f hj
  have hg₂ := Finset.sum_erase_add (Finset.univ.erase i) g hj
  have he : ∑ x ∈ (Finset.univ.erase i).erase j, f x =
      ∑ x ∈ (Finset.univ.erase i).erase j, g x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    exact hfg x hx.2 hx.1
  omega

/-- Among the families of shores with the same load there is one of maximum potential. -/
theorem exists_max_potential (F : ι → Set V)
    (hF : ∀ i, IsShore tail head (F i)) :
    ∃ G : ι → Set V, (∀ i, IsShore tail head (G i)) ∧
      (∀ a, familyLoad tail head G a = familyLoad tail head F a) ∧
      ∀ H : ι → Set V, (∀ i, IsShore tail head (H i)) →
        (∀ a, familyLoad tail head H a = familyLoad tail head F a) →
          potential H ≤ potential G := by
  classical
  let s : Finset (ι → Set V) := Finset.univ.filter fun G =>
    (∀ i, IsShore tail head (G i)) ∧
      ∀ a, familyLoad tail head G a = familyLoad tail head F a
  have hFs : F ∈ s := by simp [s, hF]
  obtain ⟨G, hG, hmax⟩ := s.exists_max_image potential ⟨F, hFs⟩
  have hg := (Finset.mem_filter.mp hG).2
  exact ⟨G, hg.1, hg.2, fun H hH hc => hmax H (by simp [s, hH, hc])⟩

/-- Every family of shores can be replaced by a cross-free one with the same load at every arc. The
digraph may be disconnected. -/
theorem uncross (F : ι → Set V) (hF : ∀ i, IsShore tail head (F i)) :
    ∃ G : ι → Set V, (∀ i, IsShore tail head (G i)) ∧
      CrossFree tail head G ∧
      ∀ a, familyLoad tail head G a = familyLoad tail head F a := by
  classical
  obtain ⟨G, hG, hc, hmax⟩ := exists_max_potential F hF
  refine ⟨G, hG, ?_, hc⟩
  intro i j
  by_contra h
  push Not at h
  obtain ⟨hij₁, hij₂, hne₁, hne₂⟩ := h
  have hij : i ≠ j := by rintro rfl; exact hij₁ (Set.Subset.refl _)
  let H : ι → Set V := fun x => if x = i then G i ∩ G j else
    if x = j then G i ∪ G j else G x
  have hHi : H i = G i ∩ G j := by simp [H]
  have hHj : H j = G i ∪ G j := by simp [H, hij.symm]
  have hHother : ∀ x, x ≠ i → x ≠ j → H x = G x := by
    intro x hxi hxj; simp [H, hxi, hxj]
  have hH : ∀ x, IsShore tail head (H x) := by
    intro x
    by_cases hxi : x = i
    · subst x; rw [hHi]
      exact ⟨hne₁,
        fun a ha => ⟨(hG i).2 a ha.1, (hG j).2 a ha.2⟩⟩
    by_cases hxj : x = j
    · subst x; rw [hHj]
      exact ⟨hne₂,
        fun a ha => ha.elim (fun ha => Or.inl ((hG i).2 a ha))
          (fun ha => Or.inr ((hG j).2 a ha))⟩
    · rw [hHother x hxi hxj]; exact hG x
  have hload : ∀ a, familyLoad tail head H a = familyLoad tail head G a := by
    intro a
    rw [familyLoad_eq_sum, familyLoad_eq_sum]
    have he := sum_two
      (fun x => if a ∈ cut tail head (G x) then 1 else 0)
      (fun x => if a ∈ cut tail head (H x) then 1 else 0) i j hij
      (fun x hxi hxj => by rw [hHother x hxi hxj])
    rw [hHi, hHj] at he
    have hd := indicator_uncross (hG i).2 (hG j).2 a
    omega
  have hle := hmax H hH (fun a => (hload a).trans (hc a))
  have hsum := sum_two (fun x => (G x).toFinset.card ^ 2)
    (fun x => (H x).toFinset.card ^ 2) i j hij
    (fun x hxi hxj => by rw [hHother x hxi hxj])
  rw [hHi, hHj] at hsum
  have hinc := potential_increment (G i) (G j)
  have ha : 0 < (G i \ G j).toFinset.card := by
    rw [Finset.card_pos, Set.toFinset_nonempty]
    exact Set.not_subset.mp hij₁
  have hb : 0 < (G j \ G i).toFinset.card := by
    rw [Finset.card_pos, Set.toFinset_nonempty]
    exact Set.not_subset.mp hij₂
  unfold potential at hle
  have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha) hb
  simp only [← Set.ncard_eq_toFinset_card'] at hle hsum hinc hp
  omega

end LucchesiYounger
