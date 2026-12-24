/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Bicolored Motzkin paths by height, and the failure of ultra log-concavity

`pnest c n` is the sum of `t ^ (height M + 1)` over bicolored Motzkin paths `M` of length `n - 1`.
For `c = true` marked level steps at height `0` are forbidden. `PeakNesting.Bijection` proves that
these are the peak-nesting polynomials defined through graphs. Coefficients are computed by a
recurrence on the length, evaluated by the kernel.
-/

@[expose] public section

open Polynomial

namespace PnestULC

/-- Steps of a bicolored Motzkin path: up, down, level, marked level. -/
inductive Step | U | D | H | Hs
  deriving DecidableEq

instance : Fintype Step :=
  ⟨{.U, .D, .H, .Hs}, fun s => by cases s <;> simp⟩

open Step

/-- `IsPath c h w`: starting at height `h`, the steps `w` stay at height `≥ 0` and end at `0`.
If `c = true`, marked level steps at height `0` are forbidden. -/
def IsPath (c : Bool) : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, U :: w => IsPath c (h + 1) w
  | 0, D :: _ => False
  | h + 1, D :: w => IsPath c h w
  | h, H :: w => IsPath c h w
  | h, Hs :: w => ¬ (c = true ∧ h = 0) ∧ IsPath c h w

/-- Largest height reached by the steps `w` starting at height `h`. -/
def height : ℕ → List Step → ℕ
  | h, [] => h
  | h, U :: w => max h (height (h + 1) w)
  | h, D :: w => max h (height (h - 1) w)
  | h, H :: w => max h (height h w)
  | h, Hs :: w => max h (height h w)

open Classical in
/-- Bicolored Motzkin paths of length `m` (with the connectedness restriction if `c`). -/
noncomputable def paths (c : Bool) (m : ℕ) : Finset (Fin m → Step) :=
  Finset.univ.filter fun w => IsPath c 0 (List.ofFn w)

/-- `Pnest_n` for `c = false`, `Pnest^c_n` for `c = true` (`n ≥ 1`). -/
noncomputable def pnest (c : Bool) (n : ℕ) : ℚ[X] :=
  ∑ w ∈ paths c (n - 1), X ^ (height 0 (List.ofFn w) + 1)

/-- The coefficients `b_0, …, b_d` (`d` the degree) are ultra log-concave:
`b_i / binom(d, i)` is log-concave. -/
def UltraLogConcave (p : ℚ[X]) : Prop :=
  ∀ i, 0 < i → i < p.natDegree →
    (p.coeff (i - 1) / (p.natDegree.choose (i - 1))) * (p.coeff (i + 1) / (p.natDegree.choose (i + 1)))
      ≤ (p.coeff i / (p.natDegree.choose i)) ^ 2

/-! ### Counting paths of bounded height -/

open Classical in
/-- Number of paths of length `m` from height `h` to `0` staying at height `≤ k`. -/
noncomputable def cnt (c : Bool) (k m h : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin m → Step =>
    IsPath c h (List.ofFn w) ∧ height h (List.ofFn w) ≤ k).card

lemma le_height (h : ℕ) (w : List Step) : h ≤ height h w := by
  cases w with
  | nil => simp [height]
  | cons s w => cases s <;> simp [height]

lemma cnt_of_lt (c : Bool) {k h : ℕ} (m : ℕ) (hk : k < h) : cnt c k m h = 0 := by
  classical
  simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro w - ⟨-, h2⟩
  have := le_height h (List.ofFn w)
  omega

lemma cnt_zero (c : Bool) (k h : ℕ) : cnt c k 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [cnt, IsPath, height, h0]

lemma univ_step : (Finset.univ : Finset Step) = {U, D, H, Hs} := by decide

lemma cnt_succ (c : Bool) {k h : ℕ} (m : ℕ) (hk : h ≤ k) :
    cnt c k (m + 1) h = cnt c k m (h + 1) + (if h = 0 then 0 else cnt c k m (h - 1))
      + cnt c k m h + (if c = true ∧ h = 0 then 0 else cnt c k m h) := by
  classical
  simp only [cnt, Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Step)).sum_comp, Fintype.sum_prod_type, univ_step]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rcases h with _ | h
  · cases c <;> simp [IsPath, height, add_assoc]
  · simp [IsPath, height, hk, add_assoc]

/-- One step of the dynamic programme on the row `h ↦ cnt c k m h`, `h ≤ k`. -/
def step (c : Bool) (k : ℕ) (l : List ℕ) : List ℕ :=
  (List.range (k + 1)).map fun h =>
    l.getD (h + 1) 0 + (if h = 0 then 0 else l.getD (h - 1) 0) + l.getD h 0
      + (if c = true ∧ h = 0 then 0 else l.getD h 0)

def row (c : Bool) (k : ℕ) : ℕ → List ℕ
  | 0 => (List.range (k + 1)).map fun h => if h = 0 then 1 else 0
  | m + 1 => step c k (row c k m)

lemma getD_map_range (f : ℕ → ℕ) (k h : ℕ) :
    ((List.range (k + 1)).map f).getD h 0 = if h ≤ k then f h else 0 := by
  by_cases hk : h ≤ k
  · simp [List.getD, hk, Nat.lt_succ_of_le hk]
  · simp [List.getD, hk]

lemma row_eq (c : Bool) (k m h : ℕ) : (row c k m).getD h 0 = cnt c k m h := by
  induction m generalizing h with
  | zero =>
    rw [row, getD_map_range]
    by_cases h1 : h ≤ k
    · rw [ite_eq_left h1, cnt_zero]
    · rw [ite_eq_right h1, cnt_of_lt c 0 (by omega)]
  | succ m ih =>
    rw [row, step, getD_map_range]
    by_cases h1 : h ≤ k
    · rw [ite_eq_left h1, cnt_succ c m h1]; simp only [ih]
    · rw [ite_eq_right h1, cnt_of_lt c _ (by omega)]

/-! ### Coefficients and degree -/

lemma coeff_pnest (c : Bool) (n i : ℕ) :
    (pnest c n).coeff (i + 2) = (cnt c (i + 1) (n - 1) 0 : ℚ) - cnt c i (n - 1) 0 := by
  classical
  have key : cnt c (i + 1) (n - 1) 0 = cnt c i (n - 1) 0 +
      ((paths c (n - 1)).filter fun w => height 0 (List.ofFn w) = i + 1).card := by
    rw [cnt, cnt, paths, Finset.filter_filter, ← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, b⟩
        rcases Nat.lt_or_ge i (height 0 (List.ofFn w)) with h | h
        · exact Or.inr ⟨a, by omega⟩
        · exact Or.inl ⟨a, h⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨a, by omega⟩
    · rw [Finset.disjoint_left]; intro w; simp only [Finset.mem_filter]; rintro ⟨-, -, h⟩ ⟨-, -, h'⟩
      omega
  rw [key, pnest, Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow, Finset.card_filter]
  push_cast
  rw [add_sub_cancel_left]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : height 0 (List.ofFn w) = i + 1
  · simp [h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- A path of length `m` from `h` to `0` has height at most `(m + h) / 2`. -/
lemma height_le (c : Bool) (w : List Step) : ∀ h, IsPath c h w →
    h ≤ w.length ∧ 2 * height h w ≤ w.length + h := by
  induction w with
  | nil => intro h hw; simp only [IsPath] at hw; subst hw; simp [height]
  | cons s w ih =>
    intro h hw
    cases s with
    | U => have := ih _ (by simpa [IsPath] using hw); simp only [height, List.length_cons]; omega
    | D =>
      rcases h with _ | h
      · simp [IsPath] at hw
      · have := ih h (by simpa [IsPath] using hw)
        simp only [height, List.length_cons, Nat.add_sub_cancel]; omega
    | H => have := ih h (by simpa [IsPath] using hw); simp only [height, List.length_cons]; omega
    | Hs =>
      have := ih h (by cases h <;> exact And.right hw); simp only [height, List.length_cons]; omega

lemma natDegree_le (c : Bool) (n : ℕ) : (pnest c n).natDegree ≤ (n - 1) / 2 + 1 := by
  classical
  refine natDegree_sum_le_of_forall_le _ _ fun w hw => ?_
  rw [natDegree_X_pow]
  have := (height_le c _ 0 (Finset.mem_filter.mp hw).2).2
  simp only [List.length_ofFn] at this
  omega

/-- If the inequality fails for the normalisation `d = D`, it fails for every smaller degree. -/
lemma not_ulc {p : ℚ[X]} {i D x y z : ℕ} (hD : p.natDegree ≤ D) (hi : 0 < i)
    (hx : p.coeff (i - 1) = x) (hy : p.coeff i = y) (hz : p.coeff (i + 1) = z) (hz0 : 0 < z)
    (h : y ^ 2 * (i * (D - i)) < x * z * ((i + 1) * (D - i + 1))) : ¬ UltraLogConcave p := by
  intro H
  set d := p.natDegree with hd
  have hid : i + 1 ≤ d := le_natDegree_of_ne_zero (by rw [hz]; exact_mod_cast hz0.ne')
  have h1 := H i hi (by omega)
  rw [← hd, hx, hy, hz] at h1
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, d = j + 1 + (e + 1) := ⟨d - j - 2, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, D = d + f := ⟨D - d, by omega⟩
  have e1 : d.choose (j + 1) * (j + 1) = d.choose j * (e + 2) := by
    rw [Nat.choose_succ_right_eq]; congr 1; omega
  have e2 : d.choose (j + 1 + 1) * (j + 2) = d.choose (j + 1) * (e + 1) := by
    rw [Nat.choose_succ_right_eq]; congr 1; omega
  have pa : 0 < d.choose j := Nat.choose_pos (by omega)
  have pb : 0 < d.choose (j + 1) := Nat.choose_pos (by omega)
  have pc : 0 < d.choose (j + 1 + 1) := Nat.choose_pos (by omega)
  have hDi : D - (j + 1) = e + 1 + f := by omega
  rw [hDi] at h
  simp only [Nat.add_sub_cancel] at h1
  generalize d.choose j = A at *
  generalize d.choose (j + 1) = B at *
  generalize d.choose (j + 1 + 1) = C at *
  have qa : (0 : ℚ) < A := by exact_mod_cast pa
  have qb : (0 : ℚ) < B := by exact_mod_cast pb
  have qc : (0 : ℚ) < C := by exact_mod_cast pc
  have e1' : (B : ℚ) * (j + 1) = A * (e + 2) := by exact_mod_cast e1
  have e2' : (C : ℚ) * (j + 2) = B * (e + 1) := by exact_mod_cast e2
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have h' : (y : ℚ) ^ 2 * ((j + 1) * (e + 1 + f)) < x * z * ((j + 2) * (e + 2 + f)) := by
    have : (y : ℚ) ^ 2 * (((j + 1 : ℕ) : ℚ) * ((e + 1 + f : ℕ) : ℚ))
        < x * z * (((j + 1 + 1 : ℕ) : ℚ) * ((e + 1 + f + 1 : ℕ) : ℚ)) := by exact_mod_cast h
    push_cast at this; nlinarith [this]
  -- `A C (j+2)(e+2) = B² (j+1)(e+1)`
  have e3 : (A : ℚ) * C * ((j + 2) * (e + 2)) = B ^ 2 * ((j + 1) * (e + 1)) := by
    calc (A : ℚ) * C * ((j + 2) * (e + 2)) = ((A : ℚ) * (e + 2)) * ((C : ℚ) * (j + 2)) := by ring
      _ = _ := by rw [← e1', e2']; ring
  have h2 : (x : ℚ) * z * ((j + 2) * (e + 2)) ≤ y ^ 2 * ((j + 1) * (e + 1)) := by
    have hB : (0 : ℚ) < B ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_right h1
      (show (0 : ℚ) ≤ ((j : ℚ) + 2) * ((e : ℚ) + 2) by positivity)
    have h5 : (y : ℚ) ^ 2 * ((A : ℚ) * C) * (((j : ℚ) + 2) * ((e : ℚ) + 2))
        = (y : ℚ) ^ 2 * ((B : ℚ) ^ 2 * (((j : ℚ) + 1) * ((e : ℚ) + 1))) := by
      rw [← e3]; ring
    refine le_of_mul_le_mul_right ?_ hB
    linarith [h4, h5]
  -- `(e+2+f)/(e+1+f) ≤ (e+2)/(e+1)`
  have h3 : (x : ℚ) * z * ((j + 2) * (e + 2 + f)) * (e + 1) ≤ y ^ 2 * ((j + 1) * (e + 1 + f)) * (e + 1) := by
    have hxz : (0 : ℚ) ≤ x * z * (j + 2) * f := by positivity
    have := mul_le_mul_of_nonneg_right h2 (show (0 : ℚ) ≤ e + 1 + f by positivity)
    nlinarith [this, hxz]
  have := mul_lt_mul_of_pos_right h' (show (0 : ℚ) < e + 1 by positivity)
  linarith

/-- Number of paths of height at most `k`, computed. -/
def N (c : Bool) (k m : ℕ) : ℕ := (row c k m).getD 0 0

lemma coeff_eq (c : Bool) (n m i : ℕ) (hm : n - 1 = m) (h : N c i m ≤ N c (i + 1) m) :
    (pnest c n).coeff (i + 2) = ((N c (i + 1) m - N c i m : ℕ) : ℚ) := by
  subst hm
  rw [coeff_pnest, Nat.cast_sub h, N, N, row_eq, row_eq]

attribute [irreducible] N

/-- Ultra log-concavity fails at `i = 15` for `n = 130`. -/
theorem not_ulc_pnest_130 : ¬ UltraLogConcave (pnest false 130) := by
  have hx : (pnest false 130).coeff (12 + 2) = ((N false (12 + 1) 129 - N false 12 129 : ℕ) : ℚ) :=
    coeff_eq false 130 129 12 rfl (by decide +kernel)
  have hy : (pnest false 130).coeff (13 + 2) = ((N false (13 + 1) 129 - N false 13 129 : ℕ) : ℚ) :=
    coeff_eq false 130 129 13 rfl (by decide +kernel)
  have hz : (pnest false 130).coeff (14 + 2) = ((N false (14 + 1) 129 - N false 14 129 : ℕ) : ℚ) :=
    coeff_eq false 130 129 14 rfl (by decide +kernel)
  have hpos : 0 < N false (14 + 1) 129 - N false 14 129 := by decide +kernel
  have hlt : (N false (13 + 1) 129 - N false 13 129) ^ 2 * (15 * (65 - 15))
      < (N false (12 + 1) 129 - N false 12 129) * (N false (14 + 1) 129 - N false 14 129) * ((15 + 1) * (65 - 15 + 1)) := by
    decide +kernel
  generalize N false (12 + 1) 129 - N false 12 129 = x at *
  generalize N false (13 + 1) 129 - N false 13 129 = y at *
  generalize N false (14 + 1) 129 - N false 14 129 = z at *
  exact not_ulc (i := 15) (D := 65) (natDegree_le _ _) (by norm_num)
    (by rw [show 15 - 1 = 12 + 2 from rfl]; exact hx)
    (by rw [show 15 = 13 + 2 from rfl]; exact hy)
    (by rw [show 15 + 1 = 14 + 2 from rfl]; exact hz) hpos hlt

/-- Ultra log-concavity fails at `i = 16` for the connected family with `n = 139`. -/
theorem not_ulc_pnestc_139 : ¬ UltraLogConcave (pnest true 139) := by
  have hx : (pnest true 139).coeff (13 + 2) = ((N true (13 + 1) 138 - N true 13 138 : ℕ) : ℚ) :=
    coeff_eq true 139 138 13 rfl (by decide +kernel)
  have hy : (pnest true 139).coeff (14 + 2) = ((N true (14 + 1) 138 - N true 14 138 : ℕ) : ℚ) :=
    coeff_eq true 139 138 14 rfl (by decide +kernel)
  have hz : (pnest true 139).coeff (15 + 2) = ((N true (15 + 1) 138 - N true 15 138 : ℕ) : ℚ) :=
    coeff_eq true 139 138 15 rfl (by decide +kernel)
  have hpos : 0 < N true (15 + 1) 138 - N true 15 138 := by decide +kernel
  have hlt : (N true (14 + 1) 138 - N true 14 138) ^ 2 * (16 * (70 - 16))
      < (N true (13 + 1) 138 - N true 13 138) * (N true (15 + 1) 138 - N true 15 138) * ((16 + 1) * (70 - 16 + 1)) := by
    decide +kernel
  generalize N true (13 + 1) 138 - N true 13 138 = x at *
  generalize N true (14 + 1) 138 - N true 14 138 = y at *
  generalize N true (15 + 1) 138 - N true 15 138 = z at *
  exact not_ulc (i := 16) (D := 70) (natDegree_le _ _) (by norm_num)
    (by rw [show 16 - 1 = 13 + 2 from rfl]; exact hx)
    (by rw [show 16 = 14 + 2 from rfl]; exact hy)
    (by rw [show 16 + 1 = 15 + 2 from rfl]; exact hz) hpos hlt

end PnestULC
