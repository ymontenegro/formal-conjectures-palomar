/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.TowerChain

@[expose] public section

/-!
# Ergodicity of the tower

The averages of a set over the classes of the tower tend to a constant, because each step that
attends to the set halves their oscillation.
-/

open MeasureTheory Set Filter
open scoped ENNReal symmDiff

namespace GaboriauLyons

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [m0 : MeasurableSpace X] {μ : Measure X}
  {ℬ : ℕ → MeasurableSpace X} {O : ℕ → ℕ → Set X} {γ : ℕ → ℕ → Γ} {D Y : ℕ → Set X}
  {U : ℕ → (X → ℝ) → X → ℝ} {φ ψ : ℕ → X → X}

theorem TowerChain.meas_bound (hc : TowerChain μ ℬ O γ D Y U φ ψ) {h : X → ℝ} (hh : Measurable h)
    (hb : ∀ x, |h x| ≤ 1) (n : ℕ) : Measurable (U n h) ∧ ∀ x, |U n h x| ≤ 1 := by
  induction n with
  | zero => rw [hc.U0]; exact ⟨hh, hb⟩
  | succ n ih =>
    have e : U (n + 1) h = fun y => (U n h y + U n h (φ n y)) / 2 := funext (hc.US n h)
    rw [e]
    refine ⟨(ih.1.add (ih.1.comp (hc.isStep n).mφ0)).div_const 2, fun x => ?_⟩
    have h1 := abs_le.1 (ih.2 x)
    have h2 := abs_le.1 (ih.2 (φ n x))
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem TowerChain.integral [Countable Γ] [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hc : TowerChain μ ℬ O γ D Y U φ ψ) (hle : ∀ n, ℬ n ≤ m0)
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) {A : Set X} (hA : MeasurableSet A)
    (hinv : ∀ n, ∀ y ∈ Y (n + 1), y ∈ A ↔ φ n y ∈ A) {h : X → ℝ} (hh : Measurable h)
    (hb : ∀ x, |h x| ≤ 1) (n : ℕ) :
    2 ^ n * ∫ y in Y n, A.indicator (U n h) y ∂μ = ∫ y, A.indicator h y ∂μ := by
  induction n with
  | zero => rw [hc.U0, hc.Y0]; simp
  | succ n ih =>
    obtain ⟨m1, b1⟩ := hc.meas_bound hh hb n
    have mg : Measurable (A.indicator (U n h)) := m1.indicator hA
    have bg : ∀ x, ‖A.indicator (U n h) x‖ ≤ 1 := fun x => by
      by_cases hx : x ∈ A
      · simpa [hx] using b1 x
      · simp [hx]
    have ig : Integrable (A.indicator (U n h)) μ :=
      Integrable.of_bound mg.aestronglyMeasurable 1 (Eventually.of_forall bg)
    have ig' : Integrable (fun y => A.indicator (U n h) (φ n y)) μ :=
      Integrable.of_bound (mg.comp (hc.isStep n).mφ0).aestronglyMeasurable 1
        (Eventually.of_forall fun x => bg _)
    have key := (hc.isStep n).integral (hle (n + 1)) hmp mg ig
    have e : ∫ y in Y (n + 1), A.indicator (U (n + 1) h) y ∂μ =
        ∫ y in Y (n + 1), (A.indicator (U n h) y + A.indicator (U n h) (φ n y)) / 2 ∂μ := by
      refine setIntegral_congr_fun (hle _ _ (hc.isStep n).mY') fun y hy => ?_
      have hi := hinv n y hy
      by_cases hyA : y ∈ A
      · simp [hyA, hi.1 hyA, hc.US]
      · simp [hyA, mt hi.2 hyA]
    rw [e, integral_div, integral_add ig.integrableOn ig'.integrableOn, key, ← ih]
    ring

/-- After attending `k` times to the set `E`, its averages vary by at most `2⁻ᵏ`. -/
theorem TowerChain.interval (hc : TowerChain μ ℬ O γ D Y U φ ψ) {E : Set X}
    (hE : ∀ N, ∃ n ≥ N, D n = E) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ∃ a b : ℝ, b - a ≤ (1 / 2) ^ k ∧
      ∀ y ∈ Y n, a ≤ U n (E.indicator fun _ => 1) y ∧ U n (E.indicator fun _ => 1) y ≤ b := by
  have stable : ∀ n (a b : ℝ),
      (∀ y ∈ Y n, a ≤ U n (E.indicator fun _ => 1) y ∧ U n (E.indicator fun _ => 1) y ≤ b) →
      ∀ y ∈ Y (n + 1), a ≤ U (n + 1) (E.indicator fun _ => 1) y ∧
        U (n + 1) (E.indicator fun _ => 1) y ≤ b := by
    intro n a b hab y hy
    have h1 := hab y ((hc.isStep n).sub hy)
    have h2 := hab _ ((hc.isStep n).maps y hy).1
    rw [hc.US]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have stable' : ∀ N (a b : ℝ),
      (∀ y ∈ Y N, a ≤ U N (E.indicator fun _ => 1) y ∧ U N (E.indicator fun _ => 1) y ≤ b) →
      ∀ n ≥ N, ∀ y ∈ Y n, a ≤ U n (E.indicator fun _ => 1) y ∧
        U n (E.indicator fun _ => 1) y ≤ b := by
    intro N a b hab n hn
    induction n, hn using Nat.le_induction with
    | base => exact hab
    | succ n _ ih => exact stable n a b ih
  induction k with
  | zero =>
    refine ⟨0, fun n hn => ⟨0, 1, by norm_num, stable' 0 0 1 (fun y _ => ?_) n hn⟩⟩
    rw [hc.U0]
    by_cases hy : y ∈ E <;> simp [hy]
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn, hDn⟩ := hE N
    obtain ⟨a, b, hab, hb⟩ := hN n hn
    obtain ⟨m, hm⟩ := (hc.isStep n).med
    rw [hDn] at hm
    refine ⟨n + 1, fun l hl => ⟨(a + m) / 2, (m + b) / 2, ?_,
      stable' (n + 1) _ _ (fun y hy => ?_) l hl⟩⟩
    · rw [pow_succ]; linarith
    · have h1 := hb y ((hc.isStep n).sub hy)
      have h2 := hb _ ((hc.isStep n).maps y hy).1
      have h3 := hm y hy
      rw [hc.US]
      exact ⟨by linarith [h2.1, h3.1], by linarith [h1.2, h3.2]⟩

theorem TowerChain.indep [Countable Γ] [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hc : TowerChain μ ℬ O γ D Y U φ ψ) (hle : ∀ n, ℬ n ≤ m0)
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) {A : Set X} (hA : MeasurableSet A)
    (hinv : ∀ n, ∀ y ∈ Y (n + 1), y ∈ A ↔ φ n y ∈ A) {E : Set X} (hEm : MeasurableSet E)
    (hE : ∀ N, ∃ n ≥ N, D n = E) : μ.real (A ∩ E) = μ.real A * μ.real E := by
  have mY : ∀ n, MeasurableSet (Y n) := fun n => by
    cases n with
    | zero => rw [hc.Y0]; exact MeasurableSet.univ
    | succ n => exact hle _ _ (hc.isStep n).mY'
  have mE : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hEm
  have bE : ∀ x, |E.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ E <;> simp [hx]
  have hU1 : ∀ n, U n (fun _ => 1) = fun _ => 1 := fun n => by
    induction n with
    | zero => exact hc.U0 _
    | succ n ih => funext y; rw [hc.US, ih]; norm_num
  -- bounds for an arbitrary invariant set
  have key : ∀ B : Set X, MeasurableSet B → (∀ n, ∀ y ∈ Y (n + 1), y ∈ B ↔ φ n y ∈ B) →
      ∀ n (a b : ℝ), (∀ y ∈ Y n, a ≤ U n (E.indicator fun _ => 1) y ∧
        U n (E.indicator fun _ => 1) y ≤ b) →
      a * μ.real B ≤ μ.real (B ∩ E) ∧ μ.real (B ∩ E) ≤ b * μ.real B := by
    intro B hB hBi n a b hab
    have i1 := hc.integral hle hmp hB hBi mE bE n
    have i2 := hc.integral hle hmp hB hBi (measurable_const (a := (1 : ℝ))) (by simp) n
    rw [hU1] at i2
    have e1 : ∫ y, B.indicator (E.indicator fun _ => (1 : ℝ)) y ∂μ = μ.real (B ∩ E) := by
      rw [indicator_indicator, integral_indicator (hB.inter hEm)]; simp
    have e2 : ∫ y, B.indicator (fun _ => (1 : ℝ)) y ∂μ = μ.real B := by
      rw [integral_indicator hB]; simp
    rw [e1] at i1
    rw [e2] at i2
    obtain ⟨m1, b1⟩ := hc.meas_bound mE bE n
    have ii : ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) → Integrable (B.indicator g) μ :=
      fun g hg hb => (Integrable.of_bound hg.aestronglyMeasurable 1
        (Eventually.of_forall hb)).indicator hB
    have i3 := ii _ m1 b1
    have i4 := ii (fun _ => (1 : ℝ)) measurable_const (by simp)
    have c1 : a * ∫ y in Y n, B.indicator (fun _ => (1 : ℝ)) y ∂μ ≤
        ∫ y in Y n, B.indicator (U n (E.indicator fun _ => 1)) y ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (i4.const_mul a).integrableOn i3.integrableOn (mY n) fun y hy => ?_
      by_cases hyB : y ∈ B
      · simpa [hyB] using (hab y hy).1
      · simp [hyB]
    have c2 : ∫ y in Y n, B.indicator (U n (E.indicator fun _ => 1)) y ∂μ ≤
        b * ∫ y in Y n, B.indicator (fun _ => (1 : ℝ)) y ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on i3.integrableOn (i4.const_mul b).integrableOn (mY n) fun y hy => ?_
      by_cases hyB : y ∈ B
      · simpa [hyB] using (hab y hy).2
      · simp [hyB]
    have p : (0 : ℝ) < 2 ^ n := by positivity
    rw [← i1, ← i2]
    constructor
    · calc _ = 2 ^ n * (a * ∫ y in Y n, B.indicator (fun _ => (1 : ℝ)) y ∂μ) := by ring
        _ ≤ _ := by gcongr
    · calc _ ≤ 2 ^ n * (b * ∫ y in Y n, B.indicator (fun _ => (1 : ℝ)) y ∂μ) := by gcongr
        _ = _ := by ring
  have hclose : ∀ k : ℕ, |μ.real (A ∩ E) - μ.real A * μ.real E| ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := hc.interval hE k
    obtain ⟨a, b, hab, hb⟩ := hN N le_rfl
    have k1 := key A hA hinv N a b hb
    have k2 := key univ MeasurableSet.univ (by simp) N a b hb
    simp only [univ_inter, probReal_univ, mul_one] at k2
    have hA0 : 0 ≤ μ.real A := measureReal_nonneg
    have hA1 : μ.real A ≤ 1 := measureReal_le_one
    have hba : 0 ≤ b - a := by linarith [k2.1, k2.2]
    have h1 : μ.real A * (b - a) ≤ b - a := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left k2.1 hA0,
      mul_le_mul_of_nonneg_left k2.2 hA0]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have := ge_of_tendsto' ht hclose
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- Ergodicity with respect to the matchings, if the sets attended to are dense. -/
theorem TowerChain.ergodic [Countable Γ] [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hc : TowerChain μ ℬ O γ D Y U φ ψ) (hle : ∀ n, ℬ n ≤ m0)
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ)
    (hdense : ∀ s, MeasurableSet s → ∀ ε : ℝ, 0 < ε → ∃ E, MeasurableSet E ∧
      (∀ N, ∃ n ≥ N, D n = E) ∧ μ.real (s ∆ E) < ε)
    {A : Set X} (hA : MeasurableSet A) (hinv : ∀ n, ∀ y ∈ Y (n + 1), y ∈ A ↔ φ n y ∈ A) :
    μ A = 0 ∨ μ Aᶜ = 0 := by
  have hsq : μ.real A = μ.real A * μ.real A := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [Real.dist_eq]
    obtain ⟨E, mE, hE, hd⟩ := hdense A hA (ε / 2) (by positivity)
    have hi := hc.indep hle hmp hA hinv mE hE
    have hA0 : 0 ≤ μ.real A := measureReal_nonneg
    have hA1 : μ.real A ≤ 1 := measureReal_le_one
    have h1 : μ.real A ≤ μ.real (A ∩ E) + μ.real (A ∆ E) := by
      refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
      by_cases hxE : x ∈ E
      exacts [Or.inl ⟨hx, hxE⟩, Or.inr (Or.inl ⟨hx, hxE⟩)]
    have h2 : μ.real (A ∩ E) ≤ μ.real A := measureReal_mono inter_subset_left
    have h3 : μ.real E ≤ μ.real A + μ.real (A ∆ E) := by
      refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
      by_cases hxA : x ∈ A
      exacts [Or.inl hxA, Or.inr (Or.inr ⟨hx, hxA⟩)]
    have h4 : μ.real A ≤ μ.real E + μ.real (A ∆ E) := by
      refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
      by_cases hxE : x ∈ E
      exacts [Or.inl hxE, Or.inr (Or.inl ⟨hx, hxE⟩)]
    rw [hi] at h1 h2
    have h5 : |μ.real E - μ.real A| ≤ ε / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 : |μ.real A * μ.real E - μ.real A * μ.real A| ≤ ε / 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hA0]
      calc _ ≤ 1 * (ε / 2) := by gcongr
        _ = _ := one_mul _
    have h7 : |μ.real A - μ.real A * μ.real E| ≤ ε / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ _ := abs_sub_le _ (μ.real A * μ.real E) _
      _ ≤ ε := by linarith
  have h01 : μ.real A = 0 ∨ μ.real A = 1 := by
    rcases eq_or_ne (μ.real A) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (by rw [mul_one]; exact hsq.symm))
  rcases h01 with h | h
  · exact Or.inl ((measureReal_eq_zero_iff).1 h)
  · refine Or.inr ((prob_compl_eq_zero_iff hA).2 ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    change ENNReal.ofReal (μ.real A) = 1
    rw [h, ENNReal.ofReal_one]

end GaboriauLyons
