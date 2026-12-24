/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import PeakNesting.Refutation

/-!
# Checks of the definitions, and the variant without the coefficient `b_0 = 0`

These results are not used by `Solution.lean`.
-/

@[expose] public section

open Polynomial

namespace UIG.Refutation

/-! ### The other reading: the sequence `b_1, …, b_d`, without the coefficient `b_0 = 0`

`p.divX = (p - p(0)) / t` has coefficients `b_1, …, b_d` and degree `d - 1`. -/

section shifted
open PnestULC

lemma not_ulc_divX (c : Bool) (n m j D : ℕ) (hm : n - 1 = m) (hD : (n - 1) / 2 + 1 = D + 1)
    (h1 : N c j m ≤ N c (j + 1) m) (h2 : N c (j + 1) m ≤ N c (j + 2) m)
    (h3 : N c (j + 2) m < N c (j + 3) m)
    (h : (N c (j + 2) m - N c (j + 1) m) ^ 2 * ((j + 2) * (D - (j + 2))) <
      (N c (j + 1) m - N c j m) * (N c (j + 3) m - N c (j + 2) m) *
        ((j + 2 + 1) * (D - (j + 2) + 1))) :
    ¬ PnestULC.UltraLogConcave (PnestULC.pnest c n).divX := by
  have hd := PnestULC.natDegree_le c n
  refine not_ulc (i := j + 2) (D := D) ?_ (by omega) ?_ ?_ ?_ (Nat.sub_pos_of_lt h3) h
  · rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  · rw [coeff_divX]; exact coeff_eq c n m j hm h1
  · rw [coeff_divX]; exact coeff_eq c n m (j + 1) hm h2
  · rw [coeff_divX]; exact coeff_eq c n m (j + 2) hm h3.le

lemma divX_map (p : ℕ[X]) :
    p.divX.map (Nat.castRingHom ℚ) = (p.map (Nat.castRingHom ℚ)).divX := by
  ext i; simp [coeff_divX]

theorem not_ulc_Pnest_130_shifted : ¬ CoeffsULC (Pnest 130).divX := fun h => by
  have := ulc_map h
  rw [divX_map, Pnest_eq 129] at this
  exact not_ulc_divX false 130 129 12 64 rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) this

theorem not_ulc_PnestC_139_shifted : ¬ CoeffsULC (PnestC 139).divX := fun h => by
  have := ulc_map h
  rw [divX_map, PnestC_eq 138] at this
  exact not_ulc_divX true 139 138 13 69 rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) this

end shifted

/-! ### Checks of the definitions against the paper -/

/-- Example 3.5: the peak-nesting vector of `a = (0,1,1,2,3,3,2,0)` is `(1,2,2,2,3,2,1,1)`. -/
example : (fun v => pnestVertex (Γ ![0, 1, 1, 2, 3, 3, 2, 0]) v) = ![1, 2, 2, 2, 3, 2, 1, 1] := by
  have h : (![0, 1, 1, 2, 3, 3, 2, 0] : Fin 8 → ℕ) ∈ DP 8 := by rw [mem_DP]; decide
  funext v
  rw [pnestVertex_eq h]
  revert v
  decide

/-- Table 2, `n = 10`: `9330 t² + 6174 t³ + 762 t⁴ + 18 t⁵`. -/
example : ∀ i : Fin 4, ((Pnest 10).coeff (i + 2) : ℚ) = (![9330, 6174, 762, 18] i : ℕ) := by
  intro i
  rw [← eq_natCast (Nat.castRingHom ℚ), ← coeff_map, Pnest_eq 9]
  fin_cases i
  · exact (PnestULC.coeff_eq false 10 9 0 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))
  · exact (PnestULC.coeff_eq false 10 9 1 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))
  · exact (PnestULC.coeff_eq false 10 9 2 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))
  · exact (PnestULC.coeff_eq false 10 9 3 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))

/-- Table 2, `n = 10`, connected: `1596 t² + 2737 t³ + 512 t⁴ + 16 t⁵`. -/
example : ∀ i : Fin 4, ((PnestC 10).coeff (i + 2) : ℚ) = (![1596, 2737, 512, 16] i : ℕ) := by
  intro i
  rw [← eq_natCast (Nat.castRingHom ℚ), ← coeff_map, PnestC_eq 9]
  fin_cases i
  · exact (PnestULC.coeff_eq true 10 9 0 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))
  · exact (PnestULC.coeff_eq true 10 9 1 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))
  · exact (PnestULC.coeff_eq true 10 9 2 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))
  · exact (PnestULC.coeff_eq true 10 9 3 rfl (by decide +kernel)).trans
      (congrArg _ (by decide +kernel))

end UIG.Refutation
