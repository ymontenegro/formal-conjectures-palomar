/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

/-!
# The clock and shift matrices

Definitions, unitarity, the Weyl relation and the norm of the commutator.
-/

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

namespace VoiculescuUnitaries

/-- The root of unity `ω = exp (2πi/n)`. -/
noncomputable def ω (n : ℕ) : ℂ := exp (2 * Real.pi * I / n)

/-- The clock matrix `Ω = diag (1, ω, …, ωⁿ⁻¹)`. -/
noncomputable def clock (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i ↦ ω n ^ (i : ℕ)

/-- The cyclic shift `S`, which sends the basis vector `e j` to `e (j + 1)`, with indices
modulo `n`. -/
def shift (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j ↦ if i = j + 1 then 1 else 0

theorem ω_pow (n : ℕ) [NeZero n] : ω n ^ n = 1 := by
  rw [ω, ← exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), exp_two_pi_mul_I]

theorem ω_eq (n : ℕ) : ω n = exp (((2 * Real.pi / n : ℝ) : ℂ) * I) := by
  rw [ω]; congr 1; push_cast; ring

theorem norm_ω (n : ℕ) : ‖ω n‖ = 1 := by
  rw [ω_eq, norm_exp_ofReal_mul_I]

theorem conj_ω_mul (n : ℕ) : star (ω n) * ω n = 1 := by
  rw [star_def, conj_mul', norm_ω]; simp

theorem clock_mem (n : ℕ) : clock n ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', clock, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, star_pow, ← mul_pow, conj_ω_mul, one_pow]

theorem shift_mem (n : ℕ) [NeZero n] : shift n ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff']
  refine Matrix.ext fun i j ↦ ?_
  simp only [shift, Matrix.mul_apply, Matrix.star_apply, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + 1)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The Weyl relation `ΩS = ωSΩ`. -/
theorem clock_mul_shift (n : ℕ) [NeZero n] :
    clock n * shift n = ω n • (shift n * clock n) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [clock, Matrix.smul_apply, diagonal_mul, mul_diagonal, shift, of_apply]
  split_ifs with h
  · subst h
    rw [mul_one, one_mul, smul_eq_mul, ← pow_succ', Fin.val_add, Fin.val_one',
      Nat.add_mod_mod, ← pow_eq_pow_mod _ (ω_pow n)]
  · simp

theorem norm_ω_sub_one (n : ℕ) : ‖ω n - 1‖ = 2 * Real.sin (Real.pi / n) := by
  have h : 0 ≤ Real.sin (Real.pi / n) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by exact_mod_cast hn))
  rw [ω_eq, mul_comm, norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg]
  · congr 2; ring
  · rw [show 2 * Real.pi / n / 2 = Real.pi / n by ring]; positivity

/-- The operator norm of the commutator is `2 sin (π/n)`. -/
theorem norm_commutator_proof (n : ℕ) [NeZero n] :
    ‖shift n * clock n - clock n * shift n‖ = 2 * Real.sin (Real.pi / n) := by
  have e : shift n * clock n - clock n * shift n = (1 - ω n) • (shift n * clock n) := by
    rw [clock_mul_shift, sub_smul, one_smul]
  rw [e, norm_smul, CStarRing.norm_of_mem_unitary (mul_mem (shift_mem n) (clock_mem n)), mul_one,
    norm_sub_rev, norm_ω_sub_one]

end VoiculescuUnitaries
