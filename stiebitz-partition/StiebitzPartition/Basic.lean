/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Partitions under degree constraints: two parts

The proof follows A. Ban, *Decomposing Weighted Graphs*, arXiv:1702.00205, which is closely based on
Stiebitz's proof. Integer degrees replace weighted degrees, so the hypothesis has `+ 1` where Ban
has twice the maximum weight. The parts of a degenerate partition may be empty here.
-/

@[expose] public section

namespace Stiebitz

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbours of `v` in `X`. -/
abbrev dg (X : Finset V) (v : V) : ℕ := (G.neighborFinset v ∩ X).card

/-- Every vertex `v` of `X` has at least `f v` neighbours in `X`. -/
def Good (f : V → ℕ) (X : Finset V) : Prop := ∀ v ∈ X, f v ≤ dg G X v

/-- Every nonempty subset `H` of `X` has a vertex `v` with at most `f v` neighbours in `H`. -/
def Degen (f : V → ℕ) (X : Finset V) : Prop :=
  ∀ H ⊆ X, H.Nonempty → ∃ v ∈ H, dg G H v ≤ f v

variable {G}

lemma dg_mono {X Y : Finset V} (h : X ⊆ Y) (v : V) : dg G X v ≤ dg G Y v :=
  card_le_card (inter_subset_inter_left h)

lemma dg_univ (v : V) : dg G univ v = G.degree v := by simp [dg]

lemma dg_add_compl (X : Finset V) (v : V) : dg G X v + dg G Xᶜ v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← card_inter_add_card_sdiff (G.neighborFinset v) X,
    sdiff_eq_inter_compl]

lemma dg_insert {X : Finset V} {y : V} (hy : y ∉ X) (v : V) :
    dg G (insert y X) v = dg G X v + if G.Adj v y then 1 else 0 := by
  by_cases h : G.Adj v y
  · rw [dg, inter_insert_of_mem (by simpa using h), card_insert_of_notMem (by simp [hy])]
    simp [h]
  · rw [dg, inter_insert_of_notMem (by simpa using h)]
    simp [h]

lemma dg_le_erase (X : Finset V) (y v : V) : dg G X v ≤ dg G (X.erase y) v + 1 := by
  rw [dg, dg, inter_erase]
  have := pred_card_le_card_erase (s := G.neighborFinset v ∩ X) (a := y)
  omega

lemma dg_insert_self (X : Finset V) (y : V) : dg G (insert y X) y = dg G X y := by
  rw [dg, inter_insert_of_notMem (by simp)]

lemma Degen.mono {f : V → ℕ} {X Y : Finset V} (h : Degen G f Y) (hXY : X ⊆ Y) : Degen G f X :=
  fun H hH => h H (hH.trans hXY)

/-- A set that is not `f`-degenerate contains a nonempty set with inner degrees above `f`. -/
lemma exists_of_not_degen {f : V → ℕ} {X : Finset V} (h : ¬ Degen G f X) :
    ∃ H ⊆ X, H.Nonempty ∧ ∀ v ∈ H, f v + 1 ≤ dg G H v := by
  simp only [Degen, not_forall, not_exists, not_and, not_le] at h
  obtain ⟨H, hH, hne, h⟩ := h
  exact ⟨H, hH, hne, h⟩

/-- A disjoint pair of good sets extends to a partition into good sets. -/
lemma extend {a b : V → ℕ} (h : ∀ v, a v + b v + 1 ≤ G.degree v) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) (ha : Good G a A) (hb : Good G b B) :
    ∃ M : Finset V, M.Nonempty ∧ Mᶜ.Nonempty ∧ Good G a M ∧ Good G b Mᶜ := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_image
    (univ.filter fun M : Finset V => A ⊆ M ∧ Disjoint M B ∧ Good G a M) card
    ⟨A, by simp [hd, ha]⟩
  simp only [mem_filter, mem_univ, true_and] at hM hmax
  obtain ⟨hAM, hMB, hg⟩ := hM
  have hBM : B ⊆ Mᶜ := fun x hx => mem_compl.2 fun hxM => disjoint_left.1 hMB hxM hx
  refine ⟨M, hA.mono hAM, hB.mono hBM, hg, fun x hx => ?_⟩
  by_cases hxB : x ∈ B
  · exact (hb x hxB).trans (dg_mono hBM x)
  by_contra hlt
  have hxM : x ∉ M := mem_compl.1 hx
  have h1 := dg_add_compl (G := G) M x
  have h2 := h x
  have := hmax (insert x M) ⟨hAM.trans (subset_insert _ _),
    disjoint_insert_left.2 ⟨hxB, hMB⟩, fun v hv => by
      rcases mem_insert.1 hv with rfl | hv
      · rw [dg_insert_self]; omega
      · exact (hg v hv).trans (dg_mono (subset_insert _ _) v)⟩
  rw [card_insert_of_notMem hxM] at this
  omega

/-- There is a nonempty proper subset that is both `a`-good and `a`-degenerate. -/
lemma exists_good_degen [Nonempty V] {a : V → ℕ} (h : ∀ v, a v + 1 ≤ G.degree v) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧ Good G a A ∧ Degen G a A := by
  classical
  -- removing a vertex from a set with inner degrees above `a` leaves a good set
  have key : ∀ H : Finset V, (∀ v ∈ H, a v + 1 ≤ dg G H v) → ∀ v ∈ H,
      (H.erase v).Nonempty ∧ Good G a (H.erase v) := by
    intro H hH v hv
    refine ⟨?_, fun x hx => ?_⟩
    · obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) (hH v hv))
      rw [mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨w, mem_erase.2 ⟨hw.1.ne', hw.2⟩⟩
    · have h1 := hH x (mem_of_mem_erase hx)
      have h2 := dg_le_erase (G := G) H v x
      omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h0 := key univ (fun v _ => by rw [dg_univ]; exact h v) v₀ (mem_univ _)
  obtain ⟨A, hA, hmin⟩ := exists_min_image
    (univ.filter fun A : Finset V => A.Nonempty ∧ Good G a A) card
    ⟨univ.erase v₀, by simpa using h0⟩
  simp only [mem_filter, mem_univ, true_and] at hA hmin
  refine ⟨A, hA.1, ?_, hA.2, ?_⟩
  · rw [← card_pos, card_compl]
    have h1 := hmin _ h0
    have h2 := card_erase_lt_of_mem (mem_univ v₀)
    rw [card_univ] at h2
    omega
  · by_contra hnd
    obtain ⟨H, hHA, ⟨v, hv⟩, hH⟩ := exists_of_not_degen hnd
    have h1 := hmin _ (key H hH v hv)
    have h2 := card_erase_lt_of_mem hv
    have h3 := card_le_card hHA
    omega

/-- Adding one vertex to a set without good subsets gives a degenerate set. -/
lemma degen_insert {a : V → ℕ} {A : Finset V} (hA : ∀ X ⊆ A, X.Nonempty → ¬ Good G a X) (y : V) :
    Degen G a (insert y A) := by
  intro H hH hne
  by_cases hE : (H.erase y).Nonempty
  · have h1 := hA (H.erase y) (by rwa [← subset_insert_iff]) hE
    simp only [Good, not_forall, not_le] at h1
    obtain ⟨x, hx, hlt⟩ := h1
    have h2 := dg_le_erase (G := G) H y x
    exact ⟨x, mem_of_mem_erase hx, by omega⟩
  · rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at hE
    obtain rfl := hE.resolve_left hne.ne_empty
    exact ⟨y, by simp, by simp [dg]⟩

/-- The sum of the inner degrees of `X`. -/
abbrev inner (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ := ∑ v ∈ X, dg G X v

lemma inner_insert {X : Finset V} {y : V} (hy : y ∉ X) :
    inner G (insert y X) = inner G X + 2 * dg G X y := by
  have h1 : ∑ v ∈ X, (if G.Adj v y then 1 else 0) = dg G X y := by
    rw [← card_filter]
    congr 1
    ext v
    simp [G.adj_comm, and_comm]
  rw [inner, sum_insert hy, dg_insert_self, sum_congr rfl fun v _ => dg_insert hy v,
    sum_add_distrib, h1]
  ring

/-- The potential of a partition, twice the function `h` used by Ban. -/
def pot (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V → ℕ) (A : Finset V) : ℕ :=
  inner G A + inner G Aᶜ + 2 * ∑ v ∈ A, b v + 2 * ∑ v ∈ Aᶜ, a v

lemma pot_compl (a b : V → ℕ) (A : Finset V) : pot G b a Aᶜ = pot G a b A := by
  simp only [pot, compl_compl]
  ring

/-- The change of the potential when `y` moves from `Aᶜ` to `A`. -/
lemma pot_insert (a b : V → ℕ) {A : Finset V} {y : V} (hy : y ∉ A) :
    pot G a b (insert y A) + 2 * dg G Aᶜ y + 2 * a y =
      pot G a b A + 2 * dg G A y + 2 * b y := by
  have hc : insert y (insert y A)ᶜ = Aᶜ := by
    rw [compl_insert, insert_erase (mem_compl.2 hy)]
  have hn : y ∉ (insert y A)ᶜ := by simp
  have h1 := inner_insert (G := G) hn
  have h2 := dg_insert_self (G := G) (insert y A)ᶜ y
  have h3 := sum_insert (f := a) hn
  rw [hc] at h1 h2 h3
  simp only [pot]
  rw [inner_insert hy, sum_insert hy, h1, h2, h3]
  ring

/-- In a degenerate partition of maximum potential, `A` contains a nonempty good set. -/
lemma exists_good_of_max [Nonempty V] {a b : V → ℕ} (h : ∀ v, a v + b v + 1 ≤ G.degree v)
    {A : Finset V} (ha : Degen G a A) (hb : Degen G b Aᶜ)
    (hmax : ∀ X, Degen G a X → Degen G b Xᶜ → pot G a b X ≤ pot G a b A) :
    ∃ X ⊆ A, X.Nonempty ∧ Good G a X := by
  by_contra hno
  push Not at hno
  have hne : Aᶜ.Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff]
    rintro rfl
    obtain ⟨v, -, hv⟩ := ha univ subset_rfl univ_nonempty
    rw [dg_univ] at hv
    have := h v
    omega
  obtain ⟨y, hy, hyb⟩ := hb Aᶜ subset_rfl hne
  have h1 := hmax (insert y A) (degen_insert hno y)
    (hb.mono (compl_subset_compl.2 (subset_insert _ _)))
  have h2 := pot_insert (G := G) a b (mem_compl.1 hy)
  have h3 := dg_add_compl (G := G) A y
  have h4 := h y
  omega

/-- Stiebitz's theorem for two parts, with functions `a` and `b`. -/
theorem partition {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V → ℕ) (h : ∀ v, a v + b v + 1 ≤ G.degree v) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, a v ≤ (G.neighborFinset v ∩ A).card) ∧
      (∀ v ∈ Aᶜ, b v ≤ (G.neighborFinset v ∩ Aᶜ).card) := by
  classical
  by_cases hex : ∃ A : Finset V, Degen G a A ∧ Degen G b Aᶜ
  · obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun A : Finset V => Degen G a A ∧ Degen G b Aᶜ) (pot G a b)
      (by simpa [Finset.Nonempty] using hex)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hmax
    obtain ⟨X, hXA, hX, hXg⟩ := exists_good_of_max h hA.1 hA.2 fun X h1 h2 => hmax X ⟨h1, h2⟩
    obtain ⟨Y, hYA, hY, hYg⟩ := exists_good_of_max (a := b) (b := a) (A := Aᶜ)
      (fun v => by have := h v; omega) hA.2 (by rw [compl_compl]; exact hA.1) fun X h1 h2 => by
        rw [pot_compl, ← compl_compl X, pot_compl]
        exact hmax Xᶜ ⟨h2, by rwa [compl_compl]⟩
    exact extend h hX hY (Finset.disjoint_of_subset_left hXA
      (Finset.disjoint_of_subset_right hYA disjoint_compl_right)) hXg hYg
  · obtain ⟨A, hA, hAc, hg, hd⟩ := exists_good_degen (G := G) (a := a)
      fun v => by have := h v; omega
    obtain ⟨B, hBA, hB, hBg⟩ := exists_of_not_degen (f := b) (X := Aᶜ) fun hb => hex ⟨A, hd, hb⟩
    exact extend h hA hB (Finset.disjoint_of_subset_right hBA disjoint_compl_right) hg
      fun v hv => (Nat.le_succ _).trans (hBg v hv)

end Stiebitz
