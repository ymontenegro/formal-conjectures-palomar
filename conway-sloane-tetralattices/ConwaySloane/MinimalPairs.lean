/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Coordinates

/-!
# Minimal pairs of vectors in different classes

This replaces Lemmas 4.2 and 4.3 and Proposition 4.4 of Cerviño and Hein. The squares of the
coordinates of every vector of `T₊ ℤ⁴` outside `3ℤ⁴` dominate a pattern, and patterns are compared
by linear inequalities in `a₀ < a₁ < a₂ < a₃`.
-/

@[expose] public section

namespace ConwaySloane

/-- Squares of the coordinates of the short vectors of the class `i`: `(3ᵢ,1,1,1)` if `k = i`,
and `(0ᵢ,4ₖ,2,2)` if `k ≠ i`. -/
def pat (i k j : Fin 4) : ℤ :=
  if k = i then (if j = i then 9 else 1) else if j = i then 0 else if j = k then 16 else 4

lemma sq_ge {x : ℤ} (n : ℕ) (h : x ≤ -n ∨ (n : ℤ) ≤ x) : (n : ℤ) ^ 2 ≤ x ^ 2 := by
  rcases h with h | h <;> nlinarith [Int.natCast_nonneg n]

set_option maxHeartbeats 4000000 in
/-- Every vector of `T₊ ℤ⁴` outside `3ℤ⁴` dominates a pattern of its class. -/
lemma exists_pat {v : Fin 4 → ℤ} (h : Mem 1 v) (hn : ¬ ∀ j, 3 ∣ v j) :
    ∃ k, ∀ j, pat (idx v) k j ≤ v j ^ 2 := by
  have hi := idx_dvd h
  generalize idx v = i at hi
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  -- the other three coordinates are not divisible by 3
  have hne : ∀ j, j ≠ i → ¬ 3 ∣ v j := by
    intro j hj hd
    apply hn
    have : 3 ∣ v 0 ∧ 3 ∣ v 1 ∧ 3 ∣ v 2 ∧ 3 ∣ v 3 := by
      clear h1 h2 h3 h4 hn
      fin_cases i <;> fin_cases j <;> simp at hi hd hj <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    intro j; fin_cases j <;> simp [this]
  have s1 : ∀ x : ℤ, ¬ 3 ∣ x → 1 ≤ x ^ 2 := fun x hx => by
    simpa using sq_ge (x := x) 1 (by omega)
  have s2 : ∀ x : ℤ, ¬ 3 ∣ x → 2 ∣ x → 4 ≤ x ^ 2 := fun x hx hy => by
    simpa using sq_ge (x := x) 2 (by omega)
  have s4 : ∀ x : ℤ, (x ≤ -4 ∨ 4 ≤ x) → 16 ≤ x ^ 2 := fun x hx => by
    simpa using sq_ge (x := x) 4 (by omega)
  have s3 : ∀ x : ℤ, (x ≤ -3 ∨ 3 ≤ x) → 9 ≤ x ^ 2 := fun x hx => by
    simpa using sq_ge (x := x) 3 (by omega)
  by_cases hbig : v i ≤ -3 ∨ 3 ≤ v i
  · refine ⟨i, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simpa [pat] using s3 _ hbig
    · simpa [pat, hj] using s1 _ (hne j hj)
  · have h0 : v i = 0 := by omega
    have hev : ∀ j, 2 ∣ v j := by
      have : 2 ∣ v 0 ∧ 2 ∣ v 1 ∧ 2 ∣ v 2 ∧ 2 ∣ v 3 := by
        clear h4 h5 h6 hn hne s1 s2 s3 s4 hi hbig
        fin_cases i <;> simp at h0 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      intro j; fin_cases j <;> simp [this]
    have : ∃ k, k ≠ i ∧ (v k ≤ -4 ∨ 4 ≤ v k) := by
      by_contra hc
      push Not at hc
      have hs : ∀ j, j ≠ i → v j = 2 ∨ v j = -2 := fun j hj => by
        have := hc j hj; have := hne j hj; have := hev j; omega
      have c0 := hs 0; have c1 := hs 1; have c2 := hs 2; have c3 := hs 3
      clear hs hc hn hne s1 s2 s3 s4 hi hbig hev h1 h2 h3 h5 h6
      fin_cases i <;> simp at c0 c1 c2 c3 h0 <;> omega
    obtain ⟨k, hk, hk4⟩ := this
    refine ⟨k, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [pat, hk, h0]
    · by_cases hjk : j = k
      · subst hjk; simpa [pat, hj] using s4 _ hk4
      · simpa [pat, hj, hk, hjk] using s2 _ (hne j hj) (hev j)

/-- The norm of a pattern. -/
def patSum (a : Fin 4 → ℝ) (i k : Fin 4) : ℝ := ∑ j, a j * pat i k j

lemma patSum_le {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) {v : Fin 4 → ℤ} {i k : Fin 4}
    (h : ∀ j, pat i k j ≤ v j ^ 2) : patSum a i k ≤ B a v v := by
  refine Finset.sum_le_sum fun j _ => ?_
  have : (pat i k j : ℝ) ≤ (v j : ℝ) ^ 2 := by exact_mod_cast h j
  nlinarith [ha j]

lemma eq_pat {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) {v : Fin 4 → ℤ} {i k : Fin 4}
    (h : ∀ j, pat i k j ≤ v j ^ 2) (he : B a v v ≤ patSum a i k) (j : Fin 4) :
    v j ^ 2 = pat i k j := by
  have hle : ∀ j ∈ Finset.univ, a j * (pat i k j : ℝ) ≤ a j * v j * v j := fun j _ => by
    have : (pat i k j : ℝ) ≤ (v j : ℝ) ^ 2 := by exact_mod_cast h j
    nlinarith [ha j]
  have := (Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) he) j (Finset.mem_univ j)
  have h2 : a j * (pat i k j : ℝ) = a j * (v j : ℝ) ^ 2 := by rw [this]; ring
  have h3 := mul_left_cancel₀ (ha j).ne' h2
  exact_mod_cast h3.symm

/-- The first value of `t` at which the two invariants differ. -/
noncomputable def t₀ (a : Fin 4 → ℝ) : ℝ :=
  min (10 * a 0 + 10 * a 1 + 2 * a 2 + 2 * a 3) (25 * a 0 + 5 * a 1 + 5 * a 2 + a 3)

set_option maxHeartbeats 4000000 in
/-- Comparison of patterns of different classes: only two pairs reach `t₀`. -/
lemma pat_pairs {a : Fin 4 → ℝ} (h0 : 0 < a 0) (h1 : a 0 < a 1) (h2 : a 1 < a 2) (h3 : a 2 < a 3)
    {i j k k' : Fin 4} (hij : i ≠ j) (h : patSum a i k + patSum a j k' ≤ t₀ a) :
    ((i = 0 ∧ k = 0 ∧ j = 1 ∧ k' = 1) ∨ (i = 1 ∧ k = 1 ∧ j = 0 ∧ k' = 0) ∨
      (i = 0 ∧ k = 0 ∧ j = 3 ∧ k' = 0) ∨ (i = 3 ∧ k = 0 ∧ j = 0 ∧ k' = 0)) ∧
      patSum a i k + patSum a j k' = t₀ a := by
  have hA := h.trans (min_le_left _ _)
  have hB := h.trans (min_le_right _ _)
  suffices hs : (i = 0 ∧ k = 0 ∧ j = 1 ∧ k' = 1) ∨ (i = 1 ∧ k = 1 ∧ j = 0 ∧ k' = 0) ∨
      (i = 0 ∧ k = 0 ∧ j = 3 ∧ k' = 0) ∨ (i = 3 ∧ k = 0 ∧ j = 0 ∧ k' = 0) by
    refine ⟨hs, le_antisymm h ?_⟩
    rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
    · refine (min_le_left _ _).trans (le_of_eq ?_)
      simp [patSum, pat, Fin.sum_univ_four]; ring
    · refine (min_le_left _ _).trans (le_of_eq ?_)
      simp [patSum, pat, Fin.sum_univ_four]; ring
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      simp [patSum, pat, Fin.sum_univ_four]; ring
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      simp [patSum, pat, Fin.sum_univ_four]; ring
  clear h
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (fin_cases k <;> fin_cases k' <;> first
        | (simp; done)
        | (exfalso
           simp [patSum, pat, Fin.sum_univ_four] at hA hB
           linarith))

/-- Contribution of the pair `(l,k)` to the difference of the invariants. -/
def f (a : Fin 4 → ℝ) (l k : Fin 4 → ℤ) : ℝ := B a l k ^ 2 - B a (Ψ l) (Ψ k) ^ 2

lemma f_comm (a : Fin 4 → ℝ) (l k : Fin 4 → ℤ) : f a l k = f a k l := by
  simp only [f, B_comm a l k, B_comm a (Ψ l) (Ψ k)]

private lemma pm {x n : ℤ} (h : x ^ 2 = n ^ 2) : x = n ∨ x = -n := sq_eq_sq_iff_eq_or_eq_neg.1 h

set_option maxHeartbeats 4000000 in
/-- The minimal vectors of the class `0`. -/
lemma eq_o0 {v : Fin 4 → ℤ} (h : Mem 1 v) (hv : ∀ j, v j ^ 2 = pat 0 0 j) :
    v = ![3, -1, -1, -1] ∨ v = ![-3, 1, 1, 1] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c0 := pm (n := 3) (hv 0)
  have c1 := pm (n := 1) (hv 1)
  have c2 := pm (n := 1) (hv 2)
  have c3 := pm (n := 1) (hv 3)
  have : (v 0 = 3 ∧ v 1 = -1 ∧ v 2 = -1 ∧ v 3 = -1) ∨
      (v 0 = -3 ∧ v 1 = 1 ∧ v 2 = 1 ∧ v 3 = 1) := by
    rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;>
      rcases c3 with c3 | c3 <;> first
        | exact Or.inl ⟨c0, c1, c2, c3⟩
        | exact Or.inr ⟨c0, c1, c2, c3⟩
        | (exfalso; omega)
  rcases this with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · left; ext i; fin_cases i <;> simp [a, b, c, d]
  · right; ext i; fin_cases i <;> simp [a, b, c, d]

set_option maxHeartbeats 4000000 in
lemma eq_o1 {v : Fin 4 → ℤ} (h : Mem 1 v) (hv : ∀ j, v j ^ 2 = pat 1 1 j) :
    v = ![1, 3, 1, -1] ∨ v = ![-1, -3, -1, 1] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c0 := pm (n := 1) (hv 0)
  have c1 := pm (n := 3) (hv 1)
  have c2 := pm (n := 1) (hv 2)
  have c3 := pm (n := 1) (hv 3)
  have : (v 0 = 1 ∧ v 1 = 3 ∧ v 2 = 1 ∧ v 3 = -1) ∨
      (v 0 = -1 ∧ v 1 = -3 ∧ v 2 = -1 ∧ v 3 = 1) := by
    rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;>
      rcases c3 with c3 | c3 <;> first
        | exact Or.inl ⟨c0, c1, c2, c3⟩
        | exact Or.inr ⟨c0, c1, c2, c3⟩
        | (exfalso; omega)
  rcases this with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · left; ext i; fin_cases i <;> simp [a, b, c, d]
  · right; ext i; fin_cases i <;> simp [a, b, c, d]

set_option maxHeartbeats 4000000 in
lemma eq_e3 {v : Fin 4 → ℤ} (h : Mem 1 v) (hv : ∀ j, v j ^ 2 = pat 3 0 j) :
    v = ![4, -2, 2, 0] ∨ v = ![-4, 2, -2, 0] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c0 := pm (n := 4) (hv 0)
  have c1 := pm (n := 2) (hv 1)
  have c2 := pm (n := 2) (hv 2)
  have c3 := pm (n := 0) (hv 3)
  simp only [neg_zero, or_self] at c3
  replace c3 : v 3 = 0 ∨ v 3 = 0 := Or.inl c3
  have : (v 0 = 4 ∧ v 1 = -2 ∧ v 2 = 2 ∧ v 3 = 0) ∨
      (v 0 = -4 ∧ v 1 = 2 ∧ v 2 = -2 ∧ v 3 = 0) := by
    rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;>
      rcases c3 with c3 | c3 <;> first
        | exact Or.inl ⟨c0, c1, c2, c3⟩
        | exact Or.inr ⟨c0, c1, c2, c3⟩
        | (exfalso; omega)
  rcases this with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · left; ext i; fin_cases i <;> simp [a, b, c, d]
  · right; ext i; fin_cases i <;> simp [a, b, c, d]

lemma Ψ_o0 : Ψ ![3, -1, -1, -1] = ![-3, -1, -1, -1] ∧ Ψ ![-3, 1, 1, 1] = ![3, 1, 1, 1] := by
  decide

lemma Ψ_o1 : Ψ ![1, 3, 1, -1] = ![1, -3, 1, -1] ∧ Ψ ![-1, -3, -1, 1] = ![-1, 3, -1, 1] := by
  decide

lemma Ψ_e3 : Ψ ![4, -2, 2, 0] = ![4, -2, 2, 0] ∧ Ψ ![-4, 2, -2, 0] = ![-4, 2, -2, 0] := by
  decide

/-- `-12 (b-a)(d-c)` in Cerviño and Hein. -/
lemma f_o0_o1 {a : Fin 4 → ℝ} {l k : Fin 4 → ℤ}
    (hl : l = ![3, -1, -1, -1] ∨ l = ![-3, 1, 1, 1])
    (hk : k = ![1, 3, 1, -1] ∨ k = ![-1, -3, -1, 1]) :
    f a l k = -12 * ((a 1 - a 0) * (a 3 - a 2)) := by
  rcases hl with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp [f, Ψ_o0, Ψ_o1, B, Fin.sum_univ_four] <;> ring

/-- `-96 a (c-b)` in Cerviño and Hein. -/
lemma f_o0_e3 {a : Fin 4 → ℝ} {l k : Fin 4 → ℤ}
    (hl : l = ![3, -1, -1, -1] ∨ l = ![-3, 1, 1, 1])
    (hk : k = ![4, -2, 2, 0] ∨ k = ![-4, 2, -2, 0]) :
    f a l k = -96 * (a 0 * (a 2 - a 1)) := by
  rcases hl with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp [f, Ψ_o0, Ψ_e3, B, Fin.sum_univ_four] <;> ring

/-- Up to `t₀`, every pair of different classes contributes with negative sign. -/
theorem f_neg {a : Fin 4 → ℝ} (h0 : 0 < a 0) (h1 : a 0 < a 1) (h2 : a 1 < a 2) (h3 : a 2 < a 3)
    {l k : Fin 4 → ℤ} (hl : Mem 1 l) (hk : Mem 1 k) (nl : ¬ ∀ j, 3 ∣ l j) (nk : ¬ ∀ j, 3 ∣ k j)
    (hne : idx l ≠ idx k) (ht : B a l l + B a k k ≤ t₀ a) : f a l k < 0 := by
  have ha : ∀ i, 0 < a i := by
    intro i; fin_cases i <;> simp <;> linarith
  obtain ⟨m, hm⟩ := exists_pat hl nl
  obtain ⟨n, hn⟩ := exists_pat hk nk
  have hlm := patSum_le ha hm
  have hkn := patSum_le ha hn
  obtain ⟨hc, he⟩ := pat_pairs h0 h1 h2 h3 hne ((add_le_add hlm hkn).trans ht)
  have el := eq_pat ha hm (by linarith)
  have ek := eq_pat ha hn (by linarith)
  have p1 : 0 < (a 1 - a 0) * (a 3 - a 2) := mul_pos (by linarith) (by linarith)
  have p2 : 0 < a 0 * (a 2 - a 1) := mul_pos h0 (by linarith)
  rcases hc with ⟨hi, rfl, hj, rfl⟩ | ⟨hi, rfl, hj, rfl⟩ | ⟨hi, rfl, hj, rfl⟩ |
    ⟨hi, rfl, hj, rfl⟩ <;> rw [hi] at el <;> rw [hj] at ek
  · rw [f_o0_o1 (eq_o0 hl el) (eq_o1 hk ek)]; linarith
  · rw [f_comm, f_o0_o1 (eq_o0 hk ek) (eq_o1 hl el)]; linarith
  · rw [f_o0_e3 (eq_o0 hl el) (eq_e3 hk ek)]; linarith
  · rw [f_comm, f_o0_e3 (eq_o0 hk ek) (eq_e3 hl el)]; linarith

/-- The value `t₀` is attained. -/
theorem exists_min (a : Fin 4 → ℝ) :
    ∃ l k, Mem 1 l ∧ Mem 1 k ∧ (¬ ∀ j, 3 ∣ l j) ∧ (¬ ∀ j, 3 ∣ k j) ∧ idx l ≠ idx k ∧
      B a l l + B a k k = t₀ a := by
  rcases min_choice (10 * a 0 + 10 * a 1 + 2 * a 2 + 2 * a 3)
    (25 * a 0 + 5 * a 1 + 5 * a 2 + a 3) with h | h
  · refine ⟨![3, -1, -1, -1], ![1, 3, 1, -1], by simp [Mem], by simp [Mem], by decide, by decide,
      by decide, ?_⟩
    rw [t₀, h]; simp [B, Fin.sum_univ_four]; ring
  · refine ⟨![3, -1, -1, -1], ![4, -2, 2, 0], by simp [Mem], by simp [Mem], by decide, by decide,
      by decide, ?_⟩
    rw [t₀, h]; simp [B, Fin.sum_univ_four]; ring

end ConwaySloane
