/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThomasWollan.Minimal

/-!
# Lemma 3.1 of Thomas–Wollan

* `linkedL_of_minDeg` (Lemma 3.1, strong form): if `|U| + 3k ≤ 2 |N(u) ∩ U| + 4` for all `u ∈ U`,
  then `(H[U], Z)` is linked for every `Z ⊆ U` with `|Z| ≤ 2k` (paths of length at most two
  through distinct common neighbours outside `Z`).
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical

theorem card_image_pairs {n : ℕ} {I : Finset (Fin n)} {s t : Fin n → V} (hD : Dist I s t) :
    (I.image s ∪ I.image t).card = 2 * I.card := by
  have hs : Set.InjOn s I := fun i hi j hj h => by
    by_contra hne; exact ((hD i hi j hj).2 hne).1 h
  have ht : Set.InjOn t I := fun i hi j hj h => by
    by_contra hne; exact ((hD i hi j hj).2 hne).2 h
  rw [card_union_of_disjoint, card_image_of_injOn hs, card_image_of_injOn ht]
  · ring
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_image] at hx hx'
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, h⟩ := hx'
    exact (hD i hi j hj).1 h.symm

theorem two_card_le {n : ℕ} {I : Finset (Fin n)} {s t : Fin n → V} {Z : Finset V}
    (hD : Dist I s t) (hZ : ∀ i ∈ I, s i ∈ Z ∧ t i ∈ Z) : 2 * I.card ≤ Z.card := by
  rw [← card_image_pairs hD]
  apply card_le_card
  intro x hx
  rcases mem_union.1 hx with hx | hx <;> rw [mem_image] at hx <;> obtain ⟨i, hi, rfl⟩ := hx
  · exact (hZ i hi).1
  · exact (hZ i hi).2

theorem common_card {H : SimpleGraph V} {U : Finset V} {a b : V} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) (hadj : ¬ H.Adj a b) :
    (nb H a ∩ U).card + (nb H b ∩ U).card + 2 ≤ U.card + ((nb H a ∩ U) ∩ (nb H b ∩ U)).card := by
  have hu := card_union_add_card_inter (nb H a ∩ U) (nb H b ∩ U)
  have hsub : (nb H a ∩ U) ∪ (nb H b ∩ U) ⊆ (U.erase a).erase b := by
    intro x hx
    simp only [mem_union, mem_inter, mem_nb] at hx
    refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, ?_⟩⟩
    · rintro rfl
      rcases hx with h | h
      · exact hadj h.1
      · exact H.loopless.irrefl x h.1
    · rintro rfl
      rcases hx with h | h
      · exact H.loopless.irrefl x h.1
      · exact hadj h.1.symm
    · rcases hx with h | h <;> exact h.2
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb⟩), card_erase_of_mem ha] at hc
  have : 2 ≤ U.card := by
    have := card_le_card (show ({a, b} : Finset V) ⊆ U by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    rw [card_pair hab] at this
    exact this
  omega

/-- **Lemma 3.1** (strong form). -/
theorem linkedL_of_minDeg {H : SimpleGraph V} {U : Finset V} {k : ℕ}
    (hdeg : ∀ u ∈ U, U.card + 3 * k ≤ 2 * (nb H u ∩ U).card + 4) :
    ∀ Z ⊆ U, Z.card ≤ 2 * k → LinkedL (rs H U) Z := by
  intro Z hZU hZk n I s t hXI hD
  have hIk : I.card ≤ k := by have := two_card_le hD hXI; omega
  let Good : Finset (Fin n) → (Fin n → V) → Prop := fun J c =>
    (∀ i ∈ J, ¬ H.Adj (s i) (t i) → c i ∈ U ∧ c i ∉ Z ∧ H.Adj (s i) (c i) ∧ H.Adj (c i) (t i)) ∧
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ H.Adj (s i) (t i) → ¬ H.Adj (s j) (t j) → c i ≠ c j)
  have hgood : ∀ J ⊆ I, ∃ c, Good J c := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; exact ⟨s, by simp [Good]⟩
    | insert j J hj ih =>
      intro hJI
      obtain ⟨c, hc1, hc2⟩ := ih ((subset_insert _ _).trans hJI)
      have hjI : j ∈ I := hJI (mem_insert_self _ _)
      by_cases hadj : H.Adj (s j) (t j)
      · refine ⟨c, fun i hi hn => ?_, fun i hi i' hi' hne hn hn' => ?_⟩
        · rcases mem_insert.1 hi with rfl | hi
          · exact absurd hadj hn
          · exact hc1 i hi hn
        · rcases mem_insert.1 hi with rfl | hi
          · exact absurd hadj hn
          rcases mem_insert.1 hi' with rfl | hi'
          · exact absurd hadj hn'
          exact hc2 i hi i' hi' hne hn hn'
      · have hsU := hZU (hXI j hjI).1
        have htU := hZU (hXI j hjI).2
        have hst : s j ≠ t j := (hD j hjI j hjI).1
        set Cm := (nb H (s j) ∩ U) ∩ (nb H (t j) ∩ U)
        set chosen := (J.filter fun i => ¬ H.Adj (s i) (t i)).image c
        set Cand := (Cm \ Z) \ chosen
        have h1 : (nb H (s j) ∩ U).card + (nb H (t j) ∩ U).card + 2 ≤ U.card + Cm.card :=
          common_card hsU htU hst hadj
        have h2 := hdeg _ hsU
        have h3 := hdeg _ htU
        have hCZ : (Cm ∩ Z).card + 2 ≤ Z.card := by
          have hsub : Cm ∩ Z ⊆ (Z.erase (s j)).erase (t j) := by
            intro x hx
            simp only [Cm, mem_inter, mem_nb] at hx
            refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hx.2⟩⟩
            · intro h; rw [h] at hx; exact H.loopless.irrefl _ hx.1.2.1
            · intro h; rw [h] at hx; exact H.loopless.irrefl _ hx.1.1.1
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.2 ⟨hst.symm, (hXI j hjI).2⟩),
            card_erase_of_mem (hXI j hjI).1] at this
          have : 2 ≤ Z.card := by
            have := two_card_le hD hXI
            have : 1 ≤ I.card := card_pos.2 ⟨j, hjI⟩
            omega
          omega
        have hsplit := card_sdiff_add_card_inter Cm Z
        have hch : chosen.card ≤ J.card := card_image_le.trans (card_filter_le _ _)
        have hJ : J.card + 1 ≤ I.card := by
          rw [← card_insert_of_notMem hj]
          exact card_le_card hJI
        have hCand : 0 < Cand.card := by
          have h5 : (Cm \ Z).card - chosen.card ≤ Cand.card := le_card_sdiff _ _
          omega
        obtain ⟨x, hx⟩ := card_pos.1 hCand
        simp only [Cand, Cm, chosen, mem_sdiff, mem_inter, mem_nb, mem_image, mem_filter] at hx
        refine ⟨Function.update c j x, fun i hi hn => ?_, fun i hi i' hi' hne hn hn' => ?_⟩
        · rcases mem_insert.1 hi with rfl | hi
          · simp only [Function.update_self]
            exact ⟨hx.1.1.1.2, hx.1.2, hx.1.1.1.1, hx.1.1.2.1.symm⟩
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp only [Function.update_of_ne hij]
            exact hc1 i hi hn
        · by_cases hij : i = j <;> by_cases hij' : i' = j
          · exact absurd (hij.trans hij'.symm) hne
          · have hi'J : i' ∈ J := (mem_insert.1 hi').resolve_left hij'
            rw [hij, Function.update_self, Function.update_of_ne hij']
            intro h
            exact hx.2 ⟨i', ⟨hi'J, hn'⟩, h.symm⟩
          · have hiJ : i ∈ J := (mem_insert.1 hi).resolve_left hij
            rw [hij', Function.update_self, Function.update_of_ne hij]
            intro h
            exact hx.2 ⟨i, ⟨hiJ, hn⟩, h⟩
          · have hiJ := (mem_insert.1 hi).resolve_left hij
            have hi'J := (mem_insert.1 hi').resolve_left hij'
            rw [Function.update_of_ne hij, Function.update_of_ne hij']
            exact hc2 i hiJ i' hi'J hne hn hn'
  obtain ⟨c, hc1, hc2⟩ := hgood I subset_rfl
  refine ⟨fun i => if H.Adj (s i) (t i) then [s i, t i] else [s i, c i, t i], ?_, ?_, ?_⟩
  · intro i hi
    have hsU := hZU (hXI i hi).1
    have htU := hZU (hXI i hi).2
    by_cases hadj : H.Adj (s i) (t i)
    · simp only [hadj, if_true]
      exact IsPathL.edge ⟨hadj, hsU, htU⟩
    · simp only [hadj, if_false]
      obtain ⟨hcU, hcZ, hsc, hct⟩ := hc1 i hi hadj
      refine IsPathL.cons (IsPathL.edge ⟨hct, hcU, htU⟩) ⟨hsc, hsU, hcU⟩ ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => hcZ (h ▸ (hXI i hi).1), (hD i hi i hi).1⟩
  · intro i hi x hx hxZ
    by_cases hadj : H.Adj (s i) (t i)
    · simp only [hadj, if_true, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr h
    · simp only [hadj, if_false, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h | h | h
      · exact Or.inl h
      · subst h; exact absurd hxZ (hc1 i hi hadj).2.1
      · exact Or.inr h
  · intro i hi j hj hij x hx hx'
    have dij := hD i hi j hj
    have dji := hD j hj i hi
    have hne := dij.2 hij
    have hmem : ∀ a ∈ I, ∀ y, y ∈ (if H.Adj (s a) (t a) then [s a, t a] else [s a, c a, t a]) →
        y = s a ∨ y = t a ∨ (¬ H.Adj (s a) (t a) ∧ y = c a) := by
      intro a ha y hy
      by_cases hadj : H.Adj (s a) (t a)
      · simp only [hadj, if_true, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · simp only [hadj, if_false, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨hadj, h⟩)
        · exact Or.inr (Or.inl h)
    have hcZ : ∀ a ∈ I, ¬ H.Adj (s a) (t a) → c a ∉ Z := fun a ha hn => (hc1 a ha hn).2.1
    rcases hmem i hi x hx with h1 | h1 | ⟨hn1, h1⟩ <;>
    rcases hmem j hj x hx' with h2 | h2 | ⟨hn2, h2⟩
    · exact hne.1 (h1.symm.trans h2)
    · exact dij.1 (h1.symm.trans h2)
    · exact hcZ j hj hn2 (by rw [← h2, h1]; exact (hXI i hi).1)
    · exact dji.1 (h2.symm.trans h1)
    · exact hne.2 (h1.symm.trans h2)
    · exact hcZ j hj hn2 (by rw [← h2, h1]; exact (hXI i hi).2)
    · exact hcZ i hi hn1 (by rw [← h1, h2]; exact (hXI j hj).1)
    · exact hcZ i hi hn1 (by rw [← h1, h2]; exact (hXI j hj).2)
    · exact hc2 i hi j hj hij hn1 hn2 (h1.symm.trans h2)

end ThomasWollan
