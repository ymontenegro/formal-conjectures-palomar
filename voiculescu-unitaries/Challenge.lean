/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The distance from the unitaries of Voiculescu to commuting unitaries

The clock matrix `Ω = diag (1, ω, …, ωⁿ⁻¹)`, with `ω = exp (2πi/n)`, and the cyclic shift `S` are
unitary matrices of size `n`. Their commutator has operator norm `2 sin (π/n)`, which tends to `0`.
D. Voiculescu (1983) proved that they nevertheless stay away from all pairs of commuting unitaries.
R. Exel and T. Loring (1989) gave an elementary proof with a winding number, and T. Loring (2014)
proved the lower bound `2 cos (π/(2n))` for `‖U - S‖ + ‖V - Ω‖` when `n ≥ 3`. The main theorem
states that this value is the minimum for every `n ≥ 2`.

The norm is the operator norm on matrices given by the Euclidean norm on `ℂⁿ`.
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

/-- The commutator of `S` and `Ω` has operator norm `2 sin (π/n)`. Hence `S` and `Ω` almost commute
when `n` is large. -/
theorem norm_commutator (n : ℕ) [NeZero n] :
    ‖shift n * clock n - clock n * shift n‖ = 2 * Real.sin (Real.pi / n) := by
  sorry

/-- **Main theorem.** For `n ≥ 2`, the minimum of `‖U - S‖ + ‖V - Ω‖` over all pairs `U`, `V` of
commuting unitary matrices of size `n` is `2 cos (π/(2n))`. The minimum is attained. The lower bound
for `n ≥ 3` is due to Loring (2014). -/
theorem isLeast_distance (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    IsLeast {d : ℝ | ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ V ∈ unitaryGroup (Fin n) ℂ,
      Commute U V ∧ d = ‖U - shift n‖ + ‖V - clock n‖} (2 * Real.cos (Real.pi / (2 * n))) := by
  sorry

/-- The same lower bound for the matrix `diag (ω, ω², …, ωⁿ)`, which Hastings and Loring use
instead of the clock matrix. -/
theorem two_cos_le_source (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (U V : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hV : V ∈ unitaryGroup (Fin n) ℂ) (hUV : Commute U V) :
    2 * Real.cos (Real.pi / (2 * n)) ≤
      ‖U - shift n‖ + ‖V - diagonal fun i : Fin n ↦ ω n ^ ((i : ℕ) + 1)‖ := by
  sorry

/-- The qualitative theorem of Voiculescu, in the form of a failure of uniformity: it is false that
for every `ε > 0` there is a `δ > 0`, independent of the size `n`, such that any two unitary
matrices whose commutator has norm less than `δ` are within `ε` of two commuting unitary
matrices. -/
theorem not_uniformly_close_to_commuting :
    ¬ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℂ),
      S ∈ unitaryGroup (Fin n) ℂ → T ∈ unitaryGroup (Fin n) ℂ → ‖S * T - T * S‖ < δ →
      ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ V ∈ unitaryGroup (Fin n) ℂ,
        Commute U V ∧ ‖U - S‖ < ε ∧ ‖V - T‖ < ε := by
  sorry

end VoiculescuUnitaries
