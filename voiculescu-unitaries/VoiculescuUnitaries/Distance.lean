/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import VoiculescuUnitaries.ArcBound
public import VoiculescuUnitaries.Basic

/-!
# The distance from the clock and shift matrices to commuting unitaries

For `n ≥ 2` the minimum of `‖U - S‖ + ‖V - Ω‖` over all pairs of commuting unitaries is
`2 cos (π/(2n))`, and it is attained at `(S, S)`.
-/

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

namespace VoiculescuUnitaries

theorem norm_sub_div_two_le_one {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ unitaryGroup (Fin n) ℂ) (hB : B ∈ unitaryGroup (Fin n) ℂ) : ‖A - B‖ / 2 ≤ 1 := by
  have := norm_sub_le A B
  rw [CStarRing.norm_of_mem_unitary hA, CStarRing.norm_of_mem_unitary hB] at this
  linarith

/-- If two arcs add up to at least `π/2 - x`, their sines add up to at least `cos x`. -/
theorem cos_le_sin_add_sin {p q x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ Real.pi / 2) (hq : 0 ≤ q)
    (hq' : q ≤ Real.pi / 2) (hx : x ≤ Real.pi / 2) (h : Real.pi / 2 - x ≤ p + q) :
    Real.cos x ≤ Real.sin p + Real.sin q := by
  have sp : 0 ≤ Real.sin p := Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith)
  have sq : 0 ≤ Real.sin q := Real.sin_nonneg_of_nonneg_of_le_pi hq (by linarith)
  have cp : 0 ≤ Real.cos p := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hp'⟩
  rcases le_total (p + q) (Real.pi / 2) with h2 | h2
  · calc Real.cos x = Real.sin (Real.pi / 2 - x) := (Real.sin_pi_div_two_sub x).symm
      _ ≤ Real.sin (p + q) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h
      _ ≤ Real.sin p + Real.sin q := by
        rw [Real.sin_add]
        nlinarith [Real.cos_le_one p, Real.cos_le_one q]
  · have : Real.cos p ≤ Real.sin q := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hq' (by linarith)
    nlinarith [Real.cos_le_one x, Real.sin_sq_add_cos_sq p, mul_nonneg sp cp]

/-- The lower bound `2 cos (π/(2n)) ≤ ‖U - S‖ + ‖V - Ω‖`. For `n ≥ 3` it is due to Loring
(2014, Theorem 2.3). -/
theorem two_cos_le (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (U V : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hV : V ∈ unitaryGroup (Fin n) ℂ) (hUV : Commute U V) :
    2 * Real.cos (Real.pi / (2 * n)) ≤ ‖U - shift n‖ + ‖V - clock n‖ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hW := clock_mul_shift n
  rw [ω_eq] at hW
  have h := arc_bound (φ := 2 * Real.pi / n) (by positivity)
    (by rw [Fintype.card_fin]; field_simp) (shift_mem n) (clock_mem n) hU hV hW hUV
  have a := norm_sub_div_two_le_one hU (shift_mem n)
  have b := norm_sub_div_two_le_one hV (clock_mem n)
  have a0 : 0 ≤ ‖U - shift n‖ / 2 := by positivity
  have b0 : 0 ≤ ‖V - clock n‖ / 2 := by positivity
  have := cos_le_sin_add_sin (x := Real.pi / (2 * n)) (Real.arcsin_nonneg.2 a0)
    (Real.arcsin_le_pi_div_two _) (Real.arcsin_nonneg.2 b0) (Real.arcsin_le_pi_div_two _)
    (div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith))
    (by
      have e : Real.pi / (2 * n) = 2 * Real.pi / n / 2 / 2 := by field_simp
      rw [e]; linarith)
  rw [Real.sin_arcsin (by linarith) a, Real.sin_arcsin (by linarith) b] at this
  linarith

/-! ### Equality at `(S, S)` -/

theorem ofNat_succ (n : ℕ) [NeZero n] (k : ℕ) : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  ext; simp [Fin.val_add]

theorem shift_pow (n : ℕ) [NeZero n] (k : ℕ) :
    shift n ^ k = of fun i j ↦ if i = j + Fin.ofNat n k then 1 else 0 := by
  induction k with
  | zero =>
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.one_apply]
  | succ k ih =>
    refine Matrix.ext fun i j ↦ ?_
    rw [pow_succ', ih, Matrix.mul_apply, Finset.sum_eq_single (j + Fin.ofNat n k)]
    · rw [shift, of_apply, of_apply, of_apply, ite_eq_left rfl, mul_one, ofNat_succ, add_assoc]
    · intro b _ hb
      rw [of_apply, ite_eq_right hb, mul_zero]
    · simp

theorem shift_pow_self (n : ℕ) [NeZero n] : shift n ^ n = 1 := by
  rw [shift_pow]
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.one_apply]

theorem clock_pow_self (n : ℕ) [NeZero n] : clock n ^ n = 1 := by
  rw [clock, diagonal_pow, ← diagonal_one]
  congr 1
  funext i
  rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, ω_pow, one_pow]

/-- The matrix `B = S*Ω` satisfies `ω^{0+1+⋯+(n-1)} Bⁿ = 1`. -/
theorem smul_star_shift_mul_clock_pow (n : ℕ) [NeZero n] :
    ω n ^ (∑ i ∈ Finset.range n, i) • (star (shift n) * clock n) ^ n = 1 := by
  set S := shift n
  set B := star S * clock n with hB
  have h1 : S * B = clock n := by
    rw [hB, ← mul_assoc, mem_unitaryGroup_iff.1 (shift_mem n), one_mul]
  have h2 : B * S = ω n • (S * B) := by
    rw [h1, hB, mul_assoc, clock_mul_shift, mul_smul_comm, ← mul_assoc,
      mem_unitaryGroup_iff'.1 (shift_mem n), one_mul]
  have h3 : ∀ k, B ^ k * S = ω n ^ k • (S * B ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, h2, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        ← pow_succ', mul_assoc]
  have h4 : ∀ k, clock n ^ k = ω n ^ (∑ i ∈ Finset.range k, i) • (S ^ k * B ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (clock n), ih, ← h1, smul_mul_assoc, mul_assoc, ← mul_assoc (B ^ k), h3,
        smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Finset.sum_range_succ, mul_assoc S,
        ← mul_assoc, ← pow_succ, ← pow_succ]
  have := h4 n
  rw [clock_pow_self, shift_pow_self, one_mul] at this
  exact this.symm

/-- A complex number `z` of modulus `1` with `ω^{0+1+⋯+(n-1)} zⁿ = 1` is at distance at most
`2 cos (π/(2n))` from `1`. -/
theorem norm_sub_one_le (n : ℕ) [NeZero n] {z : ℂ} (hz : ‖z‖ = 1)
    (h : ω n ^ (∑ i ∈ Finset.range n, i) * z ^ n = 1) :
    ‖z - 1‖ ≤ 2 * Real.cos (Real.pi / (2 * n)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set θ := arg z with hθ
  have ez : z = exp (I * θ) := by
    have := norm_mul_exp_arg_mul_I z
    rw [hz, ofReal_one, one_mul] at this
    rw [mul_comm]; exact this.symm
  have hsum : ((∑ i ∈ Finset.range n, i : ℕ) : ℂ) * 2 = n * (n - 1) := by
    have := Finset.sum_range_id_mul_two n
    have h' : ((n - 1 : ℕ) : ℂ) = n - 1 := by
      rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
    rw [← h']; exact_mod_cast this
  have e : exp (Real.pi * (n - 1) * I + n * (I * θ)) = 1 := by
    have hA : exp (Real.pi * (n - 1) * I) = ω n ^ (∑ i ∈ Finset.range n, i) := by
      rw [ω, ← exp_natCast_mul]
      congr 1
      field_simp
      linear_combination -hsum
    rw [exp_add, exp_natCast_mul, ← ez, hA, h]
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 e
  have hk' : Real.pi * (n - 1) + n * θ = k * (2 * Real.pi) := by
    have : ((Real.pi * (n - 1) + n * θ : ℝ) : ℂ) * I = ((k * (2 * Real.pi) : ℝ) : ℂ) * I := by
      push_cast; linear_combination hk
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  have h1 : -Real.pi < θ := neg_pi_lt_arg z
  have h2 : θ ≤ Real.pi := arg_le_pi z
  have k0 : 0 ≤ k := by
    have : (-1 : ℝ) < k := by
      by_contra! hc
      nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left h1 hn,
        mul_le_mul_of_nonneg_right hc Real.pi_pos.le]
    have : (-1 : ℤ) < k := by exact_mod_cast this
    omega
  have k1 : k ≤ n - 1 := by
    have : (k : ℝ) < n := by
      by_contra! hc
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h2 hn.le,
        mul_le_mul_of_nonneg_right hc Real.pi_pos.le]
    have : k < n := by exact_mod_cast this
    omega
  have k0' : (0 : ℝ) ≤ k := by exact_mod_cast k0
  have k1' : (k : ℝ) ≤ n - 1 := by exact_mod_cast k1
  set x := Real.pi / (2 * n) with hx
  have hxn : n * x = Real.pi / 2 := by rw [hx]; field_simp
  have x0 : 0 < x := by positivity
  have b1 : θ / 2 ≤ Real.pi / 2 - x := by
    refine le_of_mul_le_mul_left ?_ hn
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right k1' Real.pi_pos.le]
  have b2 : -(Real.pi / 2 - x) ≤ θ / 2 := by
    refine le_of_mul_le_mul_left ?_ hn
    nlinarith [Real.pi_pos, mul_nonneg k0' Real.pi_pos.le]
  rw [ez, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    ← Real.sin_pi_div_two_sub]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) two_pos.le
  · rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) b2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) b1

/-- The pair `(S, S)` attains the bound. -/
theorem norm_shift_sub_clock_le (n : ℕ) [NeZero n] :
    ‖shift n - clock n‖ ≤ 2 * Real.cos (Real.pi / (2 * n)) := by
  set B := star (shift n) * clock n with hB
  have uB : B ∈ unitaryGroup (Fin n) ℂ :=
    mul_mem (Unitary.star_mem (shift_mem n)) (clock_mem n)
  have e : ‖shift n - clock n‖ = ‖B - 1‖ := by
    rw [norm_sub_rev, ← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (shift_mem n)), mul_sub,
      mem_unitaryGroup_iff'.1 (shift_mem n)]
  have hN : IsStarNormal (B - 1) := ⟨by
    have h1 := mem_unitaryGroup_iff.1 uB
    have h2 := mem_unitaryGroup_iff'.1 uB
    rw [commute_iff_eq, star_sub, star_one]
    simp only [sub_mul, mul_sub, h1, h2, mul_one, one_mul]
    abel⟩
  obtain ⟨μ, hμ, hμ'⟩ := spectrum.exists_eNorm_eq_spectralRadius (B - 1)
  rw [IsStarNormal.spectralRadius_eq_nnNorm] at hμ'
  have hμn : ‖μ‖ = ‖B - 1‖ := by
    have : ‖μ‖₊ = ‖B - 1‖₊ := ENNReal.coe_injective hμ'
    exact congrArg NNReal.toReal this
  have hs : μ + 1 ∈ spectrum ℂ B := by
    have := spectrum.sub_singleton_eq B (1 : ℂ)
    rw [map_one] at this
    rw [← this, Set.sub_singleton] at hμ
    obtain ⟨z, hz, rfl⟩ := hμ
    simpa using hz
  have hz : ‖μ + 1‖ = 1 := by
    have := spectrum.subset_circle_of_unitary uB hs
    simpa using this
  have hp : ω n ^ (∑ i ∈ Finset.range n, i) * (μ + 1) ^ n = 1 := by
    have hw : ω n ^ (∑ i ∈ Finset.range n, i) ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    have h1 := spectrum.pow_mem_pow B n hs
    have h2 : B ^ n = algebraMap ℂ _ (ω n ^ (∑ i ∈ Finset.range n, i))⁻¹ := by
      rw [Algebra.algebraMap_eq_smul_one, ← smul_star_shift_mul_clock_pow n, smul_smul,
        inv_mul_cancel₀ hw, one_smul]
    rw [h2, spectrum.scalar_eq, Set.mem_singleton_iff] at h1
    rw [h1, mul_inv_cancel₀ hw]
  have := norm_sub_one_le n hz hp
  rwa [add_sub_cancel_right, hμn, ← e] at this

/-- For `n ≥ 2`, the minimum of `‖U - S‖ + ‖V - Ω‖` over all pairs of commuting unitaries is
`2 cos (π/(2n))`. -/
theorem isLeast_distance_proof (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    IsLeast {d : ℝ | ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ V ∈ unitaryGroup (Fin n) ℂ,
      Commute U V ∧ d = ‖U - shift n‖ + ‖V - clock n‖} (2 * Real.cos (Real.pi / (2 * n))) := by
  constructor
  · refine ⟨shift n, shift_mem n, shift n, shift_mem n, .refl _, ?_⟩
    have := two_cos_le n hn _ _ (shift_mem n) (shift_mem n) (.refl _)
    rw [sub_self, norm_zero, zero_add] at this ⊢
    exact this.antisymm (norm_shift_sub_clock_le n)
  · rintro d ⟨U, hU, V, hV, hUV, rfl⟩
    exact two_cos_le n hn U V hU hV hUV

/-! ### Corollaries -/

/-- The lower bound for the diagonal matrix `diag (ω, ω², …, ωⁿ) = ωΩ`. -/
theorem two_cos_le_source_proof (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (U V : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hV : V ∈ unitaryGroup (Fin n) ℂ) (hUV : Commute U V) :
    2 * Real.cos (Real.pi / (2 * n)) ≤
      ‖U - shift n‖ + ‖V - diagonal fun i : Fin n ↦ ω n ^ ((i : ℕ) + 1)‖ := by
  have e : (diagonal fun i : Fin n ↦ ω n ^ ((i : ℕ) + 1)) = ω n • clock n := by
    rw [clock, ← diagonal_smul]; congr 1; funext i; simp [pow_succ']
  have hm : star (ω n) • V ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_smul, star_star, smul_mul_smul_comm, mul_comm (ω n),
      conj_ω_mul, one_smul, mem_unitaryGroup_iff'.1 hV]
  have h := two_cos_le n hn U _ hU hm (hUV.smul_right _)
  have e' : star (ω n) • V - clock n = star (ω n) • (V - ω n • clock n) := by
    rw [smul_sub, smul_smul, conj_ω_mul, one_smul]
  rwa [e', norm_smul, norm_star, norm_ω, one_mul, ← e] at h

/-- Almost commuting unitaries need not be close to commuting unitaries, uniformly in the size. -/
theorem not_uniformly_close_to_commuting_proof :
    ¬ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℂ),
      S ∈ unitaryGroup (Fin n) ℂ → T ∈ unitaryGroup (Fin n) ℂ → ‖S * T - T * S‖ < δ →
      ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ V ∈ unitaryGroup (Fin n) ℂ,
        Commute U V ∧ ‖U - S‖ < ε ∧ ‖V - T‖ < ε := by
  intro H
  obtain ⟨δ, hδ, H⟩ := H (1 / 2) (by norm_num)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sin (Real.pi / n)) Filter.atTop (nhds 0) := by
    have := (Real.continuous_sin.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat Real.pi)
    simpa using this.const_mul 2
  obtain ⟨n, hn, hn2⟩ := ((hlim.eventually (gt_mem_nhds hδ)).and
    (Filter.eventually_ge_atTop 2)).exists
  have : NeZero n := ⟨by omega⟩
  obtain ⟨U, hU, V, hV, hUV, h₁, h₂⟩ := H n (shift n) (clock n) (shift_mem n) (clock_mem n)
    (by rwa [norm_commutator_proof])
  have h := two_cos_le n hn2 U V hU hV hUV
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h3 : Real.pi / (2 * n) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have h4 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) h3
  rw [Real.cos_pi_div_three] at h4
  linarith

end VoiculescuUnitaries
