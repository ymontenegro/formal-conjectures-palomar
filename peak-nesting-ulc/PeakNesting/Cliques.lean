/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import PeakNesting.Basic
public import Mathlib

/-! # Peak-cliques of `Γ a` through the leftmost neighbour `L a i = i - a_i` -/

@[expose] public section

namespace UIG
open Finset

variable {n : ℕ}

/-- Leftmost neighbour of `i` (or `i` itself), extended by `n` for `i ≥ n`. -/
def L (a : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then i - a ⟨i, h⟩ else n

lemma mem_DP {a : Fin n → ℕ} : a ∈ DP n ↔
    (∀ i : Fin n, a i ≤ i) ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → a j ≤ a i + 1 := by
  simp [DP]

lemma L_of_lt (a : Fin n → ℕ) (i : Fin n) : L a i = i - a i := by simp [L]

lemma L_of_ge (a : Fin n → ℕ) {i : ℕ} (h : n ≤ i) : L a i = n := by simp [L, Nat.not_lt.2 h]

lemma L_le (a : Fin n → ℕ) {i : ℕ} (h : i < n) : L a i ≤ i := by simp [L, h]

lemma L_mono {a : Fin n → ℕ} (ha : a ∈ DP n) : Monotone (L a) := by
  rw [mem_DP] at ha
  refine monotone_nat_of_le_succ fun i => ?_
  by_cases h : i + 1 < n
  · have h1 := ha.2 ⟨i, by omega⟩ ⟨i + 1, h⟩ rfl
    have h2 := ha.1 ⟨i, by omega⟩
    simp only [L, h, show i < n by omega, dite_true] at *
    omega
  · rw [L_of_ge a (by omega : n ≤ i + 1)]
    by_cases h' : i < n
    · exact (L_le a h').trans h'.le
    · rw [L_of_ge a (by omega)]

lemma adj_iff (a : Fin n → ℕ) {u v : Fin n} (h : u < v) : (Γ a).Adj u v ↔ L a v ≤ u := by
  simp [Γ, L_of_lt, h, h.not_gt]

/-- Peak-edges `(i, j)` are the `j` with `L j < L (j+1)`, together with `i = L j`. -/
lemma isPeakEdge_iff {a : Fin n → ℕ} (ha : a ∈ DP n) (i j : Fin n) :
    IsPeakEdge (Γ a) i j ↔ L a j = i ∧ L a j < L a (j + 1) := by
  have hm := L_mono ha
  have hj := L_le a j.2
  -- non-adjacency of `i` and `j + 1`
  have hr : ∀ i : Fin n, i ≤ j → ((∀ j' : Fin n, (j' : ℕ) = j + 1 → ¬ (Γ a).Adj i j') ↔
      (i : ℕ) < L a (j + 1)) := by
    intro i hij
    have hij' : (i : ℕ) ≤ j := hij
    by_cases h : (j : ℕ) + 1 < n
    · constructor
      · intro H
        have := H ⟨j + 1, h⟩ rfl
        rw [adj_iff a (by rw [Fin.lt_def]; simp only; omega)] at this
        simpa using this
      · intro H j' hj'
        rw [adj_iff a (by rw [Fin.lt_def]; omega), hj']
        omega
    · rw [L_of_ge a (by omega)]
      exact ⟨fun _ => i.2, fun _ j' hj' => absurd j'.2 (by omega)⟩
  constructor
  · rintro (⟨rfl, H⟩ | ⟨hij, h1, h2, h3⟩)
    · have h4 := (hr i le_rfl).1 fun j' _ => H j'
      have : L a i = i := by
        by_contra hne
        have hlt : L a i < i := lt_of_le_of_ne hj hne
        refine H ⟨L a i, by omega⟩ (((adj_iff a ?_).2 le_rfl).symm)
        exact hlt
      exact ⟨this, by omega⟩
    · have h4 := (hr i hij.le).1 h2
      rw [adj_iff a hij] at h1
      have hij' : (i : ℕ) < j := hij
      have : (i : ℕ) ≤ L a j := by
        by_contra hlt
        refine h3 ⟨i - 1, by omega⟩ (by simp only; omega) ((adj_iff a ?_).2 ?_)
        · rw [Fin.lt_def]; simp only; omega
        · simp only; omega
      exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    have hij : i ≤ j := by rw [Fin.le_def]; omega
    rcases hij.eq_or_lt with rfl | hlt
    · refine Or.inl ⟨rfl, fun v hv => ?_⟩
      rcases lt_trichotomy i v with h | h | h
      · rw [adj_iff a h] at hv
        have h' : (i : ℕ) < v := h
        have := hm (show (i : ℕ) + 1 ≤ v by omega)
        omega
      · exact hv.ne h
      · have hv := hv.symm
        rw [adj_iff a h] at hv
        have h' : (v : ℕ) < i := h
        omega
    · refine Or.inr ⟨hlt, (adj_iff a hlt).2 h1.le, (hr i hij).2 (by omega), fun i' hi' => ?_⟩
      have h' : (i : ℕ) < j := hlt
      rw [adj_iff a (by rw [Fin.lt_def]; omega)]
      omega

/-- `pn a v`: number of `j < n` with `L j < L (j+1)` and `L j ≤ v ≤ j`. -/
def pn (a : Fin n → ℕ) (v : ℕ) : ℕ :=
  #{j ∈ range n | L a j < L a (j + 1) ∧ L a j ≤ v ∧ v ≤ j}

lemma pnestVertex_eq {a : Fin n → ℕ} (ha : a ∈ DP n) (v : Fin n) :
    pnestVertex (Γ a) v = pn a v := by
  classical
  symm
  refine Finset.card_bij
    (fun j hj => Finset.Icc ⟨L a j, (L_le a (mem_range.1 (mem_filter.1 hj).1)).trans_lt
      (mem_range.1 (mem_filter.1 hj).1)⟩ ⟨j, mem_range.1 (mem_filter.1 hj).1⟩) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hj2, hj3, hj4⟩ := by simpa using hj
    simp only [mem_filter, peakCliques, mem_image, mem_univ, true_and, mem_Icc]
    refine ⟨⟨(_, _), (isPeakEdge_iff ha _ _).2 ⟨rfl, hj2⟩, rfl⟩, ?_, ?_⟩
    · exact hj3
    · exact hj4
  · intro j hj j' hj' h
    have e1 : L a j ≤ j := L_le a (mem_range.1 (mem_filter.1 hj).1)
    have e2 : L a j' ≤ j' := L_le a (mem_range.1 (mem_filter.1 hj').1)
    have h1 := (Finset.ext_iff.1 h ⟨j, mem_range.1 (mem_filter.1 hj).1⟩).1
      (by simp only [mem_Icc, Fin.le_def]; omega)
    have h2 := (Finset.ext_iff.1 h ⟨j', mem_range.1 (mem_filter.1 hj').1⟩).2
      (by simp only [mem_Icc, Fin.le_def]; omega)
    simp only [mem_Icc, Fin.le_def] at h1 h2
    omega
  · intro C hC
    simp only [mem_filter, peakCliques, mem_image, mem_univ, true_and, Prod.exists] at hC
    obtain ⟨⟨i, j, hp, rfl⟩, hv⟩ := hC
    rw [isPeakEdge_iff ha] at hp
    simp only [mem_Icc, Fin.le_def] at hv
    refine ⟨j, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      exact ⟨j.2, hp.2, by omega, hv.2⟩
    · congr 1
      exact Fin.ext hp.1

/-- Every value `L j`, `j < n`, is the left end of a unique peak-clique, whose right end is `≥ j`. -/
lemma exists_end {a : Fin n → ℕ} (ha : a ∈ DP n) {j : ℕ} (hj : j < n) :
    ∃ k, j ≤ k ∧ k < n ∧ L a k = L a j ∧ L a k < L a (k + 1) := by
  induction h : n - j using Nat.strong_induction_on generalizing j with
  | _ d ih =>
    rcases (L_mono ha (Nat.le_succ j)).eq_or_lt with he | hlt
    · have hj' : j + 1 < n := by
        by_contra hc
        rw [Nat.succ_eq_add_one, L_of_ge a (by omega : n ≤ j + 1)] at he
        have := L_le a hj
        omega
      obtain ⟨k, h1, h2, h3, h4⟩ := ih (n - (j + 1)) (by omega) hj' rfl
      exact ⟨k, by omega, h2, h3.trans he.symm, h4⟩
    · exact ⟨j, le_rfl, hj, rfl, hlt⟩

/-- `v` is the left end of some peak-clique. -/
def IsStart (a : Fin n → ℕ) (v : ℕ) : Prop := ∃ j < n, L a j = v

/-- `v` is the right end of some peak-clique. -/
def IsEnd (a : Fin n → ℕ) (v : ℕ) : Prop := L a v < L a (v + 1)

open Classical in
lemma card_start {a : Fin n → ℕ} (ha : a ∈ DP n) (v : ℕ) :
    #{j ∈ range n | L a j < L a (j + 1) ∧ L a j = v} = if IsStart a v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, hj, rfl⟩ := h
    obtain ⟨k, -, h2, h3, h4⟩ := exists_end ha hj
    rw [card_eq_one]
    refine ⟨k, ?_⟩
    ext x
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨-, x2, x3⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hx | hx
      · have := L_mono ha (show x + 1 ≤ k by omega); omega
      · have := L_mono ha (show k + 1 ≤ x by omega); omega
    · rintro rfl; exact ⟨h2, h4, h3⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro j hj ⟨-, h2⟩
    exact h ⟨j, mem_range.1 hj, h2⟩

open Classical in
/-- From `v` to `v+1` one loses the clique ending at `v` and gains the one starting at `v+1`. -/
lemma pn_succ {a : Fin n → ℕ} (ha : a ∈ DP n) {v : ℕ} (hv : v + 1 < n) :
    pn a (v + 1) + (if IsEnd a v then 1 else 0) =
      pn a v + (if IsStart a (v + 1) then 1 else 0) := by
  have hLv := L_le a (show v < n by omega)
  have e1 : pn a v = #{j ∈ range n | L a j < L a (j + 1) ∧ L a j ≤ v ∧ v + 1 ≤ j}
      + (if IsEnd a v then 1 else 0) := by
    have : #{j ∈ range n | IsEnd a v ∧ j = v} = if IsEnd a v then 1 else 0 := by
      split_ifs with h
      · rw [card_eq_one]; exact ⟨v, by
          ext x; simp only [mem_filter, mem_range, mem_singleton, h, true_and]; omega⟩
      · simp [h]
    rw [← this, pn, ← card_union_of_disjoint]
    · congr 1; ext j
      simp only [mem_filter, mem_union, mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        rcases h4.eq_or_lt with rfl | h5
        · exact Or.inr ⟨h1, h2, rfl⟩
        · exact Or.inl ⟨h1, h2, h3, h5⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, rfl⟩)
        · exact ⟨h1, h2, h3, by omega⟩
        · exact ⟨h1, h2, hLv, le_rfl⟩
    · rw [disjoint_left]; intro j; simp only [mem_filter]; rintro ⟨-, -, -, h⟩ ⟨-, -, h'⟩; omega
  have e2 : pn a (v + 1) = #{j ∈ range n | L a j < L a (j + 1) ∧ L a j ≤ v ∧ v + 1 ≤ j}
      + (if IsStart a (v + 1) then 1 else 0) := by
    rw [← card_start ha, pn, ← card_union_of_disjoint]
    · congr 1; ext j
      simp only [mem_filter, mem_union, mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        rcases h3.eq_or_lt with h5 | h5
        · exact Or.inr ⟨h1, h2, h5⟩
        · exact Or.inl ⟨h1, h2, by omega, h4⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2, by omega, h4⟩
        · have := L_le a h1; exact ⟨h1, h2, by omega, by omega⟩
    · rw [disjoint_left]; intro j; simp only [mem_filter]; rintro ⟨-, -, h, -⟩ ⟨-, -, h'⟩; omega
  omega

lemma pn_pos {a : Fin n → ℕ} (ha : a ∈ DP n) {v : ℕ} (hv : v < n) : 0 < pn a v := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_end ha hv
  have := L_le a hv
  exact card_pos.2 ⟨k, by simp only [mem_filter, mem_range]; exact ⟨h2, h4, by omega, h1⟩⟩

lemma pn_first {a : Fin n → ℕ} (ha : a ∈ DP n) (hn : 0 < n) : pn a 0 = 1 := by
  classical
  have h0 : L a 0 = 0 := Nat.le_zero.1 (L_le a hn)
  have := card_start ha 0
  rw [ite_eq_left (show IsStart a 0 from ⟨0, hn, h0⟩)] at this
  rw [← this, pn]
  congr 1; ext j; simp

lemma pn_last (a : Fin n → ℕ) (hn : 0 < n) : pn a (n - 1) = 1 := by
  have h1 := L_le a (show n - 1 < n by omega)
  have h2 : L a (n - 1 + 1) = n := L_of_ge a (by omega)
  rw [pn, card_eq_one]
  refine ⟨n - 1, ?_⟩
  ext j
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨h, -, -, h'⟩; omega
  · rintro rfl; exact ⟨by omega, by omega, h1, le_rfl⟩

lemma pnest_le_iff {a : Fin n → ℕ} (ha : a ∈ DP n) (k : ℕ) :
    pnest (Γ a) ≤ k ↔ ∀ v < n, pn a v ≤ k := by
  rw [pnest, Finset.sup_le_iff]
  constructor
  · intro h v hv
    have := h ⟨v, hv⟩ (mem_univ _)
    rwa [pnestVertex_eq ha] at this
  · intro h v _
    rw [pnestVertex_eq ha]
    exact h v v.2

/-- "`Γ_a` is connected if and only if `a_2, …, a_n ≥ 1`", in terms of `L`. -/
lemma connected_iff {a : Fin n → ℕ} (ha : a ∈ DP n) (hn : 0 < n) :
    (Γ a).Connected ↔ ∀ v, v + 1 < n → L a (v + 1) ≤ v := by
  constructor
  · intro hc v hv
    by_contra hlt
    have key : ∀ x y : Fin n, (Γ a).Adj x y → x < y → ((x : ℕ) ≤ v ↔ (y : ℕ) ≤ v) := by
      intro x y hxy h
      rw [adj_iff a h] at hxy
      have h' : (x : ℕ) < y := h
      refine ⟨fun hx => ?_, fun hy => by omega⟩
      by_contra hy
      have := L_mono ha (show v + 1 ≤ y by omega)
      omega
    have key2 : ∀ x y : Fin n, (Γ a).Walk x y → ((x : ℕ) ≤ v ↔ (y : ℕ) ≤ v) := by
      intro x y p
      induction p with
      | nil => rfl
      | cons h _ ih =>
        refine Iff.trans ?_ ih
        rcases lt_or_gt_of_ne h.ne with h' | h'
        · exact key _ _ h h'
        · exact (key _ _ h.symm h').symm
    obtain ⟨p⟩ := hc.preconnected ⟨v, by omega⟩ ⟨v + 1, hv⟩
    have := (key2 _ _ p).1 le_rfl
    simp only at this
    omega
  · intro h
    have h0 : ∀ v (hv : v < n), (Γ a).Reachable ⟨0, hn⟩ ⟨v, hv⟩ := by
      intro v
      induction v with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ v ih =>
        intro hv
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ((adj_iff a ?_).2 (h v hv)))
        rw [Fin.lt_def]; simp
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun x y => (h0 x x.2).symm.trans (h0 y y.2)⟩

end UIG
