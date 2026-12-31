/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.Recurrence
public import CsokaLippner.SpecialMoments

@[expose] public section

/-!
# The constants

The choice of the number of steps, and the bound by a multiple of `log (2 / ε) ^ 3`.
-/

namespace CsokaLippner
open Classical Real

variable {c₀ : ℝ} {d : ℕ}

/-- The largest counter of a small family, where `L = log (2 / ε)`. -/
noncomputable def maxCounter (c₀ : ℝ) (d : ℕ) (L : ℝ) : ℕ :=
  ⌊(L + log (1 / (c₀^2 / (16 * d^2 * (d+1)^2)))) / log (1 + c₀^3 / (128 * d^3 * (d+1)^3))⌋₊

lemma le_maxCounter (hc : 0 < c₀) (hd : 3 ≤ d) {L : ℝ} {i : ℕ} (h : familyBound c₀ d i ≤ exp L) :
    i ≤ maxCounter c₀ d L := by
  have hdr : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold familyBound at h
  unfold maxCounter
  set β := c₀^2 / (16 * (d:ℝ)^2 * (d+1)^2)
  set r := c₀^3 / (128 * (d:ℝ)^3 * (d+1)^3)
  have hβ : 0 < β := by positivity
  have hr : 0 < r := by positivity
  have hl : 0 < log (1 + r) := log_pos (by linarith)
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hl, ← log_pow, one_div, log_inv]
  have h1 := log_le_log (by positivity) h
  rw [log_exp, log_mul (by positivity) (by positivity)] at h1
  linarith

/-- All the constants together: twice the total time is at most `C L ^ 3`. -/
theorem exists_constants (hc : 0 < c₀) (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, log 2 ≤ L →
    ∀ δ : ℝ, 0 < δ → log (1 / (2*δ)) ≤ L →
    ∃ K : ℕ, 4 * d * (1 + 4 * ((maxCounter c₀ d L * (maxCounter c₀ d L + 1) : ℕ) : ℝ)) <
        K * (c₀ / (4 * d * (d + 1)) * c₀) ∧
      (2 * totalTime δ c₀ d K : ℝ) ≤ C * L ^ 3 := by
  have hdr : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / log 2 := ⟨_, rfl⟩
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨g, hg⟩ : ∃ g, g = c₀ / (4 * d * (d + 1)) * c₀ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = log (1 + c₀^3 / (128 * (d:ℝ)^3 * (d+1)^3)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    have : 0 < c₀^3 / (128 * (d:ℝ)^3 * (d+1)^3) := by positivity
    rw [hw]; exact log_pos (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = |log (1 / (c₀^2 / (16 * (d:ℝ)^2 * (d+1)^2)))| := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; exact abs_nonneg _
  obtain ⟨z, hz⟩ : ∃ z, z = log (1 + c₀ / (4 * d)) := ⟨_, rfl⟩
  have hz0 : 0 < z := by
    have : 0 < c₀ / (4 * (d:ℝ)) := by positivity
    rw [hz]; exact log_pos (by linarith)
  set a := (1 + b * u) / w with ha
  have ha0 : 0 < a := by positivity
  set k := 4 * d * (u^2 + 4 * (a * (a + u))) / g + u^2 with hk
  have hk0 : 0 < k := by positivity
  set q := 2 * (1 / z + u) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨2 * (q * (u^2 + 2 * k)), by positivity, fun L hL δ hδ hlog => ?_⟩
  have hL0 : 0 < L := hl2.trans_le hL
  have huL : 1 ≤ u * L := by
    rw [hu, one_div, ← div_eq_inv_mul, one_le_div hl2]; exact hL
  have huL2 : 1 ≤ u^2 * L^2 := by rw [← mul_pow]; exact one_le_pow₀ huL
  set I := maxCounter c₀ d L with hI
  have hIa : (I:ℝ) ≤ a * L := by
    have h1 : (L + log (1 / (c₀^2 / (16 * (d:ℝ)^2 * (d+1)^2)))) / w ≤ a * L := by
      rw [ha, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hw0.le
      have : log (1 / (c₀^2 / (16 * (d:ℝ)^2 * (d+1)^2))) ≤ b := by rw [hb]; exact le_abs_self _
      nlinarith
    have h2 : (I:ℝ) ≤ max ((L + log (1 / (c₀^2 / (16 * (d:ℝ)^2 * (d+1)^2)))) / w) 0 := by
      rw [hI, maxCounter, ← hw]
      rcases le_total 0 ((L + log (1 / (c₀^2 / (16 * (d:ℝ)^2 * (d+1)^2)))) / w) with h | h
      · exact (Nat.floor_le h).trans (le_max_left _ _)
      · rw [Nat.floor_of_nonpos h]; simp
    exact h2.trans (max_le h1 (by positivity))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ((I * (I + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hΛ2 : Λ ≤ a * (a + u) * L^2 := by
    rw [hΛ]; push_cast
    calc (I:ℝ) * (I + 1) ≤ (a * L) * (a * L + u * L) :=
          mul_le_mul hIa (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  rw [← hg, ← hΛ]
  refine ⟨⌊4 * d * (1 + 4 * Λ) / g⌋₊ + 1, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (4 * d * (1 + 4 * Λ) / g)
    rw [div_lt_iff₀ hg0] at this
    push_cast; exact this
  · set K := ⌊4 * d * (1 + 4 * Λ) / g⌋₊ + 1 with hK
    have hKk : (K:ℝ) ≤ k * L^2 := by
      have h1 : (K:ℝ) ≤ 4 * d * (1 + 4 * Λ) / g + 1 := by
        rw [hK]; push_cast
        exact add_le_add_left (Nat.floor_le (by positivity)) 1
      have h2 : 4 * d * (1 + 4 * Λ) / g ≤ 4 * d * (u^2 + 4 * (a * (a + u))) / g * L^2 := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hg0.le
        have : 1 + 4 * Λ ≤ (u^2 + 4 * (a * (a + u))) * L^2 := by nlinarith
        calc _ ≤ 4 * (d:ℝ) * ((u^2 + 4 * (a * (a + u))) * L^2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      rw [hk, add_mul]; linarith
    have hp : (goodSteps δ (c₀ / (4*d)) : ℝ) ≤ q * L := by
      unfold goodSteps
      rw [← hz]
      push_cast
      have h1 : (⌈log (1 / (2 * δ)) / z⌉₊ : ℝ) ≤ L / z + 1 := by
        rcases le_total 0 (log (1 / (2 * δ)) / z) with h | h
        · exact (Nat.ceil_lt_add_one h).le.trans
            (add_le_add_left (div_le_div_of_nonneg_right hlog hz0.le) 1)
        · rw [Nat.ceil_eq_zero.2 h]; push_cast; positivity
      have h2 : L / z = 1 / z * L := by ring
      rw [hq]; nlinarith
    unfold totalTime
    push_cast
    set p := (goodSteps δ (c₀ / (4*d)) : ℝ)
    have hp0 : 0 ≤ p := Nat.cast_nonneg _
    calc 2 * (p + 2 * p * K) = 2 * (p * (1 + 2 * K)) := by ring
      _ ≤ 2 * ((q * L) * ((u^2 + 2 * k) * L^2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hp ?_ (by positivity) (by positivity))
              (by norm_num)
          nlinarith
      _ = _ := by ring

end CsokaLippner
