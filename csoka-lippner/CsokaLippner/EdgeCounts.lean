/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.ExpandingFamilies

@[expose] public section

/-!
# Counting edges

The number of edges between two sets of vertices, regular and admissible graphs, and the parity of
matched sets.
-/

namespace CsokaLippner
open Classical in
/-- The number of ordered pairs of adjacent vertices in `A × B`. In particular `ed G A Aᶜ` is the
number of edges that leave `A`, and `ed G A A` counts each edge twice. -/
noncomputable def ed {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun e => e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2).card

variable {V : Type*} [Fintype V] {G M : SimpleGraph V} {A B C D : Set V} {d : ℕ}

lemma ed_mono (h : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u ∈ C ∧ v ∈ D) : ed G A B ≤ ed G C D := by
  classical
  refine Finset.card_le_card fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨(h _ he.1 _ he.2.1 he.2.2).1, (h _ he.1 _ he.2.1 he.2.2).2, he.2.2⟩

lemma ed_comm (A B : Set V) : ed G A B = ed G B A := by
  classical
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.2.1, he.1, he.2.2.symm⟩
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢; exact h.symm
  · rintro ⟨a, b⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨(b, a), by simpa using ⟨he.2.1, he.1, he.2.2.symm⟩, rfl⟩

lemma ed_union_right (h : Disjoint B C) : ed G A (B ∪ C) = ed G A B + ed G A C := by
  classical
  unfold ed
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.1 h h1.2.1 h2.2.1

lemma ed_union_left (h : Disjoint A B) : ed G (A ∪ B) C = ed G A C + ed G B C := by
  rw [ed_comm, ed_union_right h, ed_comm, ed_comm C B]

lemma ed_union_le_left : ed G (A ∪ B) C ≤ ed G A C + ed G B C := by
  classical
  unfold ed
  refine (Finset.card_le_card (fun e he => ?_)).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_union] at he ⊢
  tauto

lemma ed_union_le_right : ed G A (B ∪ C) ≤ ed G A B + ed G A C := by
  rw [ed_comm, ed_comm A B, ed_comm A C]; exact ed_union_le_left

/-- `G` is `d`-regular. -/
def IsRegular (G : SimpleGraph V) (d : ℕ) : Prop := ∀ v, ed G {v} Set.univ = d

lemma sum_ed_le {ι : Type*} (T : Finset ι) (f : ι → Set V)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (f i) (f j)) (hs : ∀ i ∈ T, f i ⊆ A) :
    ∑ i ∈ T, ed G (f i) B ≤ ed G A B := by
  classical
  unfold ed
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun e he => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨i, hi, h1, h2⟩ := he
    exact ⟨hs i hi h1, h2⟩
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.1 (hd i hi j hj hij) h1.1 h2.1

lemma ed_eq_sum [DecidablePred (· ∈ A)] :
    ed G A B = ∑ v ∈ Finset.univ.filter (· ∈ A), ed G {v} B := by
  classical
  unfold ed
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ.filter (· ∈ A))]
  · refine Finset.sum_congr rfl fun v hv => ?_
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hv ⊢
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hv, h2⟩, h1⟩
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
    exact he.1

lemma ncard_filter [DecidablePred (· ∈ A)] : (Finset.univ.filter (· ∈ A)).card = A.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext; simp

lemma IsRegular.univ (h : IsRegular G d) (A : Set V) : ed G A Set.univ = d * A.ncard := by
  classical
  rw [ed_eq_sum, Finset.sum_congr rfl (fun v _ => h v), Finset.sum_const, ncard_filter,
    smul_eq_mul, mul_comm]

lemma IsRegular.le_left (h : IsRegular G d) (A B : Set V) : ed G A B ≤ d * A.ncard := by
  rw [← h.univ]; exact ed_mono fun u hu v _ _ => ⟨hu, trivial⟩

lemma IsRegular.le_right (h : IsRegular G d) (A B : Set V) : ed G A B ≤ d * B.ncard := by
  rw [ed_comm]; exact h.le_left _ _

/-- A set that `M` matches within itself has even cardinality. -/
lemma even_of_matched (hM : IsMatching G M) (h : ∀ v ∈ A, ∃ w ∈ A, M.Adj v w) :
    Even A.ncard := by
  classical
  choose! f hf using h
  have : ∑ v ∈ Finset.univ.filter (· ∈ A), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun v _ => f v) (fun _ _ => by decide) ?_ ?_ ?_
    · intro v hv _ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact (hf v hv).2.ne h.symm
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (hf v hv).1
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hM.2 _ _ _ (hf _ (hf v hv).1).2 (hf v hv).2.symm
  rw [Finset.sum_const, ncard_filter, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

/-- If `M` matches `A` into `B`, then `A` has at most as many vertices as `B`. -/
lemma ncard_le_of_matched (hM : IsMatching G M) (h : ∀ v ∈ A, ∃ w ∈ B, M.Adj v w) :
    A.ncard ≤ B.ncard := by
  choose! f hf using h
  refine Set.ncard_le_ncard_of_injOn f (fun v hv => (hf v hv).1) ?_ (Set.toFinite _)
  intro a ha b hb hab
  have h2 := (hf b hb).2
  rw [← hab] at h2
  exact hM.2 _ _ _ (hf a ha).2.symm h2.symm

/-- Admissibility: more than `d` edges leave any set of odd size `s` with `3 ≤ s ≤ N - 3`. -/
def IsAdmissible (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ A : Set V, Odd A.ncard → 3 ≤ A.ncard → A.ncard + 3 ≤ Fintype.card V → d + 1 ≤ ed G A Aᶜ

end CsokaLippner
