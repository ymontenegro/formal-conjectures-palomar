/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Invariant
public import ConwaySloane.MinimalPairs

/-!
# Ordered parameters: the invariant separates the two lattices
-/

@[expose] public section

namespace ConwaySloane

/-- Every coordinate of `v` is divisible by `3`, that is, `v ∈ 3ℤ⁴`. -/
def All3 (v : Fin 4 → ℤ) : Prop := ∀ j, 3 ∣ v j

instance : DecidablePred All3 := fun v => inferInstanceAs (Decidable (∀ j, 3 ∣ v j))

lemma idx_of_all3 {v : Fin 4 → ℤ} (h : All3 v) : idx v = 0 := by simp [idx, h 0]

lemma all3_flip (i : Fin 4) (v : Fin 4 → ℤ) : All3 (flip i v) ↔ All3 v := by
  simp only [All3, dvd_flip]

/-- Involution that cancels the pairs with exactly one entry in `3ℤ⁴`. -/
def τ (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
  if All3 p.1 ∧ ¬ All3 p.2 then (flip 0 (flip (idx p.2) p.1), p.2)
  else if ¬ All3 p.1 ∧ All3 p.2 then (p.1, flip 0 (flip (idx p.1) p.2))
  else p

lemma flip2 (i : Fin 4) (v : Fin 4 → ℤ) : flip 0 (flip i (flip 0 (flip i v))) = v := by
  rw [flip_comm i 0, flip_flip, flip_flip]

lemma τ_τ (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : τ (τ p) = p := by
  obtain ⟨l, k⟩ := p
  by_cases hl : All3 l <;> by_cases hk : All3 k <;> simp [τ, hl, hk, all3_flip, flip2]

lemma mem_flip2 {v : Fin 4 → ℤ} (h : Mem 1 v) (h3 : All3 v) (i : Fin 4) :
    Mem 1 (flip 0 (flip i v)) := by
  have h1 := h.flip (Or.inl rfl) (h3 i)
  have h2 := h1.flip (Or.inr rfl) (i := 0) ((dvd_flip i 0 v).2 (h3 0))
  simpa using h2

lemma B_flip2 (a : Fin 4 → ℝ) (i : Fin 4) (v : Fin 4 → ℤ) :
    B a (flip 0 (flip i v)) (flip 0 (flip i v)) = B a v v := by
  rw [B_flip, B_flip]

lemma τ_mem {a : Fin 4 → ℝ} {t : ℝ} {p : (Fin 4 → ℤ) × (Fin 4 → ℤ)} (hp : p ∈ pairs 1 a t) :
    τ p ∈ pairs 1 a t := by
  obtain ⟨l, k⟩ := p
  obtain ⟨hl, hk, h⟩ := hp
  simp only at hl hk h
  unfold τ
  split_ifs with h1 h2
  · exact ⟨mem_flip2 hl h1.1 _, hk, by simpa only [B_flip2] using h⟩
  · exact ⟨hl, mem_flip2 hk h2.2 _, by simpa only [B_flip2] using h⟩
  · exact ⟨hl, hk, h⟩

lemma f_cancel (a : Fin 4 → ℝ) {l : Fin 4 → ℤ} (k : Fin 4 → ℤ) (hl : All3 l) :
    f a l k + f a (flip 0 (flip (idx k) l)) k = 0 := by
  have h1 : Ψ l = flip 0 l := by rw [Ψ, idx_of_all3 hl]
  have h2 : Ψ (flip 0 (flip (idx k) l)) = flip (idx k) l := by
    rw [Ψ, idx_of_all3 (by simpa only [all3_flip] using hl), flip_flip]
  have h3 : B a (flip 0 l) (flip (idx k) k) = B a (flip 0 (flip (idx k) l)) k := by
    rw [← B_flip_left, flip_comm]
  rw [f, f, h1, h2, show Ψ k = flip (idx k) k from rfl, B_flip, h3]
  ring

/-- Lemma 3.6 and Corollary 3.7 of Cerviño and Hein: only pairs of different nonzero classes
survive. -/
lemma f_add_τ (a : Fin 4 → ℝ) (l k : Fin 4 → ℤ) :
    f a l k + f a (τ (l, k)).1 (τ (l, k)).2 =
      if ¬ All3 l ∧ ¬ All3 k ∧ idx l ≠ idx k then 2 * f a l k else 0 := by
  have same : idx l = idx k → f a l k = 0 := fun h => by
    rw [f, Ψ, Ψ, h, B_flip, sub_self]
  by_cases hl : All3 l <;> by_cases hk : All3 k
  · simp [τ, hl, hk, same (by rw [idx_of_all3 hl, idx_of_all3 hk])]
  · simpa [τ, hl, hk] using f_cancel a k hl
  · have := f_cancel a l hk
    rw [f_comm a k l, f_comm a _ l] at this
    simpa [τ, hl, hk] using this
  · by_cases h : idx l = idx k
    · simp [τ, hl, hk, h, same h]
    · simp [τ, hl, hk, h, two_mul]

/-- `Ψ` turns the invariant of `L₋` into a sum over `L₊`. -/
lemma S_neg_eq {a : Fin 4 → ℝ} (t : ℝ) :
    S (-1) a t = ∑ᶠ p ∈ pairs 1 a t, B a (Ψ p.1) (Ψ p.2) ^ 2 := by
  symm
  have hself : ∀ v, B a (Ψ v) (Ψ v) = B a v v := fun v => B_flip a _ v v
  refine finsum_mem_eq_of_bijOn (Prod.map Ψ Ψ) ⟨?_, ?_, ?_⟩ fun _ _ => rfl
  · rintro ⟨v, w⟩ ⟨hv, hw, h⟩
    exact ⟨hv.Ψ (Or.inl rfl), hw.Ψ (Or.inl rfl), by simpa [hself] using h⟩
  · rintro ⟨v, w⟩ - ⟨v', w'⟩ - h
    simp only [Prod.map, Prod.mk.injEq] at h
    exact Prod.ext (by simpa using congrArg Ψ h.1) (by simpa using congrArg Ψ h.2)
  · rintro ⟨v, w⟩ ⟨hv, hw, h⟩
    refine ⟨(Ψ v, Ψ w), ⟨?_, ?_, by simpa [hself] using h⟩, by simp⟩
    · simpa using hv.Ψ (Or.inr rfl)
    · simpa using hw.Ψ (Or.inr rfl)

/-- If `0 < a₀ < a₁ < a₂ < a₃`, the invariants differ at `t₀ a`. -/
theorem S_lt_of_sorted {a : Fin 4 → ℝ} (h0 : 0 < a 0) (h1 : a 0 < a 1) (h2 : a 1 < a 2)
    (h3 : a 2 < a 3) : S 1 a (t₀ a) < S (-1) a (t₀ a) := by
  have ha : ∀ i, 0 < a i := by
    intro i; fin_cases i <;> simp <;> linarith
  have hfin := finite_pairs ha 1 (t₀ a)
  rw [S_neg_eq, S, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ← sub_neg, ← Finset.sum_sub_distrib]
  change ∑ p ∈ hfin.toFinset, f a p.1 p.2 < 0
  have hτ : ∑ p ∈ hfin.toFinset, f a (τ p).1 (τ p).2 = ∑ p ∈ hfin.toFinset, f a p.1 p.2 := by
    refine Finset.sum_nbij' τ τ ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [Set.Finite.mem_toFinset] at *; exact τ_mem hp
    · intro p hp; rw [Set.Finite.mem_toFinset] at *; exact τ_mem hp
    · intro p _; exact τ_τ p
    · intro p _; exact τ_τ p
    · intro p _; rfl
  have hneg : ∑ p ∈ hfin.toFinset, (f a p.1 p.2 + f a (τ p).1 (τ p).2) < 0 := by
    have hterm : ∀ p ∈ hfin.toFinset, (¬ All3 p.1 ∧ ¬ All3 p.2 ∧ idx p.1 ≠ idx p.2) →
        f a p.1 p.2 < 0 := by
      intro p hp hc
      obtain ⟨hl, hk, ht⟩ := (Set.Finite.mem_toFinset _).1 hp
      exact f_neg h0 h1 h2 h3 hl hk hc.1 hc.2.1 hc.2.2 ht.le
    refine Finset.sum_neg' (fun p hp => ?_) ?_
    · rw [f_add_τ a p.1 p.2]
      split_ifs with hc
      · linarith [hterm p hp hc]
      · exact le_rfl
    · obtain ⟨l, k, hl, hk, nl, nk, hne, ht⟩ := exists_min a
      have hp : (l, k) ∈ hfin.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hl, hk, ht⟩
      refine ⟨(l, k), hp, ?_⟩
      have hc : ¬ All3 l ∧ ¬ All3 k ∧ idx l ≠ idx k := ⟨nl, nk, hne⟩
      rw [f_add_τ a l k, ite_eq_left hc]
      linarith [hterm _ hp hc]
  rw [Finset.sum_add_distrib, hτ] at hneg
  linarith

end ConwaySloane
