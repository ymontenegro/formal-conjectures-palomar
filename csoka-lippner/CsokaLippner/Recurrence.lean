/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# The numerical recurrence

Lemma 4.25, Corollary 4.26 and the recurrence that ends Section 4.6. This file has only inequalities
between real numbers.
-/

namespace CsokaLippner
open Real

noncomputable section

/-- The number of good indices of Lemma 4.25 before `N`. -/
def goodCount (a : ℕ → ℝ) (c : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k => 2 * c * a k * (1 - a k) ≤ a (k + 1) - a k).card

lemma goodCount_succ (a : ℕ → ℝ) (c : ℝ) (N : ℕ) : goodCount a c (N+1) =
    goodCount a c N + if 2 * c * a N * (1 - a N) ≤ a (N + 1) - a N then 1 else 0 := by
  unfold goodCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- A number of good indices that is enough to go from `δ` to `1 - δ`. -/
def goodSteps (δ c : ℝ) : ℕ := 2 * ⌈log (1 / (2 * δ)) / log (1 + c)⌉₊

/-- **Lemma 4.25** with a lower bound `δ` for the initial value and denominator `log (1 + c)`. -/
theorem lemma_4_25' (a : ℕ → ℝ) (c δ : ℝ) (N : ℕ) (hc : 0 < c) (hc1 : c < 1)
    (h0 : 0 < δ) (h02 : δ < 1 / 2) (hδ : δ ≤ a 0) (hmono : Monotone a)
    (hg : goodSteps δ c ≤ goodCount a c N) : 1 - δ < a N := by
  set q := ⌈log (1 / (2 * δ)) / log (1 + c)⌉₊ with hq
  have hlc : 0 < log (1 + c) := log_pos (by linarith)
  have hl : 0 < log (1 / (2 * δ)) := log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hpow : 1 / 2 ≤ δ * (1 + c) ^ q := by
    have h1 : log (1 / (2 * δ)) ≤ q * log (1 + c) := by
      rw [← div_le_iff₀ hlc]; exact Nat.le_ceil _
    rw [← log_pow] at h1
    have h2 := (log_le_log_iff (by positivity) (by positivity)).1 h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have A : ∀ n, 1 / 2 ≤ a n ∨ δ * (1 + c) ^ goodCount a c n ≤ a n := by
    intro n
    induction n with
    | zero => right; simpa [goodCount] using hδ
    | succ n ih =>
      have hm := hmono (Nat.le_succ n)
      rcases ih with h | h
      · exact Or.inl (h.trans hm)
      rcases le_or_gt (1 / 2) (a n) with h' | h'
      · exact Or.inl (h'.trans hm)
      right
      rw [goodCount_succ]
      split_ifs with hs
      · have hp : 0 < a n := lt_of_lt_of_le (by positivity) h
        rw [pow_succ]
        nlinarith [mul_pos hc hp, mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + c by linarith)]
      · simpa using h.trans hm
  have B : ∀ n j, q + j ≤ goodCount a c n → 1 - a n ≤ 1 / 2 * (1 - c) ^ j := by
    intro n
    induction n with
    | zero => intro j hj; simp [goodCount] at hj; omega
    | succ n ih =>
      intro j hj
      have hm := hmono (Nat.le_succ n)
      by_cases h : q + j ≤ goodCount a c n
      · linarith [ih j h]
      have hgs := goodCount_succ a c n
      split_ifs at hgs with hs
      swap
      · omega
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · have h2 : goodCount a c (n+1) = q := by omega
        rcases A (n+1) with h3 | h3
        · simp; linarith
        · rw [h2] at h3; simp; linarith
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
        have h1 := ih i (by omega)
        have hi : (1 - c) ^ i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h5 : 1 / 2 ≤ a n := by linarith
        have h6 : 0 ≤ (1 - c) ^ i := pow_nonneg (by linarith) _
        rw [pow_succ]
        rcases le_or_gt 1 (a n) with h7 | h7
        · have : 0 ≤ (1 - c) ^ i * (1 - c) := mul_nonneg h6 (by linarith)
          linarith
        · nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 h7.le) (sub_nonneg.2 h5)),
            mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - c by linarith)]
  have hB := B N q (by unfold goodSteps at hg; omega)
  have h1 : (1 - c) ^ q * (1 + c) ^ q < 1 := by
    rw [← mul_pow]
    exact pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega)
  have h2 : 0 < (1 + c) ^ q := by positivity
  have h3 : (1 - c) ^ q < 2 * δ := by
    have h4 : 0 ≤ (1 - c) ^ q := pow_nonneg (by linarith) _
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon h2.le]
  linarith

/-- **Lemma 4.25**, with denominator `log (1 + c)`. -/
theorem lemma_4_25 (a : ℕ → ℝ) (c : ℝ) (N : ℕ) (hc : 0 < c) (hc1 : c < 1)
    (h0 : 0 < a 0) (h02 : a 0 < 1 / 2) (hmono : Monotone a)
    (hg : 2 * ⌈log (1 / (2 * a 0)) / log (1 + c)⌉₊ ≤
      ((Finset.range N).filter fun k => 2 * c * a k * (1 - a k) ≤ a (k + 1) - a k).card) :
    1 - a 0 < a N :=
  lemma_4_25' a c (a 0) N hc hc1 h0 h02 le_rfl hmono hg

/-- The arithmetic of the inequality that replaces (12). Here `bX` and `bB` are the numbers of edges
that leave `X` and `B`, `Y` counts the edges between `B` and `H ∪ TM ∪ O`, and `eTT` those between
`B` and the tough vertices. -/
theorem weighted_balance (d c₀ η bX bB Y eTT P S TB TE dX dB : ℝ) (hd : 3 ≤ d)
    (hη : 0 < η) (hη1 : η ≤ 1 / (2 * (d + 1))) (hη2 : η ≤ c₀ / (4 * d))
    (hY : 0 ≤ Y) (hTB : 0 ≤ TB)
    (h7 : eTT ≤ d * TB + d * TE + d / (d + 1) * Y) (hbB : bB = Y + eTT)
    (hgr : bX + d * S ≤ P + eTT - Y) (hP : P ≤ 2 * d * dX + 2 * d * dB)
    (hdX : 0 ≤ dX) (hdB : 0 ≤ dB) (hTBS : TB ≤ S) (hbX : c₀ / 2 * TB ≤ bX) :
    bX / 2 + η * bB ≤ 2 * d * (1 + η) * (dX + dB + TE / 2) := by
  have hd1 : 0 < d + 1 := by linarith
  have e1 : η * (2 * (d + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hη1
  have e2 : η * (4 * d) ≤ c₀ := by rwa [le_div_iff₀ (by positivity)] at hη2
  have h7' : (1 + η) * eTT ≤ (1 + η) * (d * TB + d * TE + d / (d + 1) * Y) :=
    mul_le_mul_of_nonneg_left h7 (by linarith)
  have hc' : (1 + η) * (d / (d + 1)) ≤ 1 - η := by
    rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith
  have hY' := mul_le_mul_of_nonneg_right hc' hY
  have hT := mul_le_mul_of_nonneg_right e2 hTB
  have hS : d * TB ≤ d * S := mul_le_mul_of_nonneg_left hTBS (by linarith)
  have hn : 0 ≤ η * d * (dX + dB) := by positivity
  subst hbB
  nlinarith

/-- **Corollary 4.26**: in `K` steps, one of the two sequences grows by a fixed proportion. -/
theorem cor_4_26 (x b φ : ℕ → ℝ) (c₀ η d Λ : ℝ) (n K : ℕ)
    (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 8) (hd : 3 ≤ d) (hΛ : 0 ≤ Λ)
    (hK : 4 * d * (1 + 4 * Λ) < K * (η * c₀))
    (hx : Monotone x) (hb : Monotone b) (hx0 : ∀ m, 0 ≤ x m) (hb0 : ∀ m, 0 ≤ b m)
    (hx1 : ∀ m, x m ≤ 1) (hb1 : ∀ m, b m ≤ 1)
    (ha : ∀ m, n ≤ m → m < n + K → c₀ / 2 * (x m * (1 - x m)) + η * c₀ * (b m * (1 - b m)) ≤
      2 * d * (1 + η) * ((x (m+1) - x m) + (b (m+1) - b m) + (φ (m+1) - φ m) / 2))
    (hφ : φ (n+K) - φ n ≤ Λ * ((b (n+K) - b n) + min (b (n+K)) (1 - b (n+K)))) :
    c₀ / 2 * (x n * (1 - x n)) ≤ x (n+K) - x n ∨ c₀ / 2 * (b n * (1 - b n)) ≤ b (n+K) - b n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have half : ∀ f : ℕ → ℝ, Monotone f → (∀ m, 0 ≤ f m) → (∀ m, f m ≤ 1) →
      f (n+K) - f n < c₀ / 2 * (f n * (1 - f n)) → ∀ m, n ≤ m → m < n + K →
      f n * (1 - f n) / 2 ≤ f m * (1 - f m) := by
    intro f hf f0 f1 h m hm hm'
    have g1 := hf hm
    have g2 := hf hm'.le
    have g3 := f0 n
    have g4 := f1 n
    have g5 : (1 - f n) / 2 ≤ 1 - f m := by
      have : c₀ / 2 * (f n * (1 - f n)) ≤ 1 / 2 * (1 * (1 - f n)) := by
        apply mul_le_mul (by linarith) _ (mul_nonneg g3 (by linarith)) (by norm_num)
        exact mul_le_mul_of_nonneg_right g4 (by linarith)
      linarith
    calc f n * (1 - f n) / 2 = f n * ((1 - f n) / 2) := by ring
      _ ≤ f m * (1 - f m) := mul_le_mul g1 g5 (by linarith) (g3.trans g1)
  have hX := half x hx hx0 hx1 h1
  have hB := half b hb hb0 hb1 h2
  set A := x n * (1 - x n) with hA
  set D := b n * (1 - b n) with hD
  have sum : ∀ j ≤ K, j * (c₀ / 4 * A + η * c₀ / 2 * D) ≤
      2 * d * (1 + η) * ((x (n+j) - x n) + (b (n+j) - b n) + (φ (n+j) - φ n) / 2) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have i1 := ih (by omega)
      have i2 := ha (n+j) (by omega) (by omega)
      have i3 := hX (n+j) (by omega) (by omega)
      have i4 := hB (n+j) (by omega) (by omega)
      have i5 := mul_le_mul_of_nonneg_left i3 (show 0 ≤ c₀ / 2 by positivity)
      have i6 := mul_le_mul_of_nonneg_left i4 (show 0 ≤ η * c₀ by positivity)
      rw [show n + (j+1) = n + j + 1 by omega]
      push_cast
      linarith
  have hs := sum K le_rfl
  have hA0 : 0 ≤ A := mul_nonneg (hx0 n) (by linarith [hx1 n])
  have hD0 : 0 ≤ D := mul_nonneg (hb0 n) (by linarith [hb1 n])
  have hDpos : 0 < D := by
    have := hb (Nat.le_add_right n K)
    by_contra h
    have : D = 0 := le_antisymm (not_lt.1 h) hD0
    rw [this] at h2; linarith
  have hmin : min (b (n+K)) (1 - b (n+K)) ≤ 3 * D := by
    have hb' := hb (Nat.le_add_right n K)
    have hD1 : D ≤ b n := by have := hb0 n; nlinarith
    rcases le_or_gt (b n) (1/2) with h | h
    · refine (min_le_left _ _).trans ?_
      have : b n ≤ 2 * D := by have := hb0 n; nlinarith
      nlinarith
    · refine (min_le_right _ _).trans ?_
      have : 1 - b n ≤ 2 * D := by have := hb1 n; nlinarith
      linarith
  have hφ' : φ (n+K) - φ n ≤ Λ * (4 * D) :=
    hφ.trans (mul_le_mul_of_nonneg_left (by nlinarith) hΛ)
  have hc₀D : c₀ / 2 * D ≤ D / 2 := by nlinarith
  have hrhs : 2 * d * (1 + η) * ((x (n+K) - x n) + (b (n+K) - b n) + (φ (n+K) - φ n) / 2) ≤
      2 * d * (1 + η) * (c₀ / 2 * A + D / 2 + 2 * Λ * D) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hrhs2 : 2 * d * (1 + η) * (c₀ / 2 * A + D / 2 + 2 * Λ * D) ≤
      2 * d * 2 * (c₀ / 2 * A + D / 2 + 2 * Λ * D) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hK8 : 8 * d ≤ K := by
    have : (K:ℝ) * (η * c₀) ≤ K * (1/8) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg K)
    have : 0 ≤ d * Λ := by positivity
    nlinarith
  have k1 := mul_le_mul_of_nonneg_right hK8 (show 0 ≤ c₀ / 4 * A by positivity)
  have k2 := mul_lt_mul_of_pos_right hK hDpos
  nlinarith

/-- The number of steps of the whole recurrence. -/
def totalTime (δ c₀ d : ℝ) (K : ℕ) : ℕ := goodSteps δ (c₀ / (4*d)) +
    2 * goodSteps δ (c₀ / (4*d)) * K

/-- The recurrence of Section 4.6: the inequalities cannot hold during `totalTime` steps. -/
theorem recurrence_false (x b φ : ℕ → ℝ) (c₀ η d Λ δ : ℝ) (K : ℕ)
    (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 8) (hd : 3 ≤ d) (hΛ : 0 ≤ Λ)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hK : 4 * d * (1 + 4 * Λ) < K * (η * c₀))
    (hx : Monotone x) (hb : Monotone b) (hb0 : ∀ m, 0 ≤ b m) (hbx : ∀ m, b m ≤ x m)
    (hx0 : δ ≤ x 0) (hx1 : ∀ m, x m ≤ 1 - δ)
    (ha : ∀ m < totalTime δ c₀ d K, c₀ / 2 * (x m * (1 - x m)) + η * c₀ * (b m * (1 - b m)) ≤
      2 * d * (1 + η) * ((x (m+1) - x m) + (b (m+1) - b m) + (φ (m+1) - φ m) / 2))
    (hφ : ∀ n k, n + k ≤ totalTime δ c₀ d K →
      φ (n+k) - φ n ≤ Λ * ((b (n+k) - b n) + min (b (n+k)) (1 - b (n+k))))
    (hini : ∀ m < totalTime δ c₀ d K, b (m+1) ≤ δ → c₀ * (x m * (1 - x m)) ≤
        2 * d * (x (m+1) - x m)) :
    False := by
  set c := c₀ / (4*d) with hcdef
  set q := goodSteps δ c with hq
  have hcd : c * (4 * d) = c₀ := by rw [hcdef]; field_simp
  have hcp : 0 < c := by positivity
  have hcs : c ≤ 1/12 := by nlinarith
  have hT : totalTime δ c₀ d K = q + 2 * q * K := rfl
  have xpos : ∀ m, 0 ≤ x m := fun m => (hb0 m).trans (hbx m)
  -- The initial phase.
  have hbq : δ < b q := by
    by_contra h
    push Not at h
    have : goodCount x c q = q := by
      unfold goodCount
      rw [Finset.filter_true_of_mem, Finset.card_range]
      intro m hm
      rw [Finset.mem_range] at hm
      have := hini m (by rw [hT]; omega) ((hb (show m+1 ≤ q by omega)).trans h)
      rw [← hcd] at this
      by_contra h'
      push Not at h'
      nlinarith
    have := lemma_4_25' x c δ q hcp (by linarith) hδ hδ2 hx0 hx (by rw [this])
    linarith [hx1 q]
  -- The blocks of `K` steps.
  let A : ℕ → ℝ := fun j => x (q + j*K)
  let D : ℕ → ℝ := fun j => b (q + j*K)
  have hmul : Monotone fun j : ℕ => q + j*K := fun i j h => by
    dsimp only; exact Nat.add_le_add_left (Nat.mul_le_mul_right K h) q
  have alt : ∀ j < 2*q, 2 * c * A j * (1 - A j) ≤ A (j+1) - A j ∨
      2 * c * D j * (1 - D j) ≤ D (j+1) - D j := by
    intro j hj
    have hle : q + j*K + K ≤ totalTime δ c₀ d K := by
      rw [hT]; have := Nat.mul_le_mul_right K (show j+1 ≤ 2*q by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hb1 : ∀ m, b m ≤ 1 := fun m => by linarith [hbx m, hx1 m]
    have hxx : ∀ m, x m ≤ 1 := fun m => by linarith [hx1 m]
    have e : q + (j+1)*K = q + j*K + K := by ring
    have hcc : 2 * c ≤ c₀ / 2 := by nlinarith
    rcases cor_4_26 x b φ c₀ η d Λ (q+j*K) K hc hc1 hη hη1 hd hΛ hK hx hb xpos hb0 hxx hb1
      (fun m _ hm => ha m (by omega)) (hφ _ _ hle) with h | h
    · left
      change 2 * c * x (q+j*K) * (1 - x (q+j*K)) ≤ x (q+(j+1)*K) - x (q+j*K)
      rw [e]
      have := mul_le_mul_of_nonneg_right hcc
        (mul_nonneg (xpos (q+j*K)) (sub_nonneg.2 (hxx (q+j*K))))
      linarith
    · right
      change 2 * c * b (q+j*K) * (1 - b (q+j*K)) ≤ b (q+(j+1)*K) - b (q+j*K)
      rw [e]
      have := mul_le_mul_of_nonneg_right hcc
        (mul_nonneg (hb0 (q+j*K)) (sub_nonneg.2 (hb1 (q+j*K))))
      linarith
  have hcount : 2*q ≤ goodCount A c (2*q) + goodCount D c (2*q) := by
    unfold goodCount
    refine le_trans ?_ (Finset.card_union_le _ _)
    rw [← Finset.filter_or, Finset.filter_true_of_mem, Finset.card_range]
    intro j hj
    exact alt j (Finset.mem_range.1 hj)
  have hA0 : δ ≤ A 0 := hx0.trans (hx (Nat.zero_le _))
  have hD0 : δ ≤ D 0 := by simpa [D] using hbq.le
  rcases Nat.lt_or_ge (goodCount A c (2*q)) q with h | h
  · have := lemma_4_25' D c δ (2*q) hcp (by linarith) hδ hδ2 hD0 (hb.comp hmul) (by omega)
    linarith [hbx (q + 2*q*K), hx1 (q + 2*q*K)]
  · have := lemma_4_25' A c δ (2*q) hcp (by linarith) hδ hδ2 hA0 (hx.comp hmul) h
    linarith [hx1 (q + 2*q*K)]

end
end CsokaLippner
