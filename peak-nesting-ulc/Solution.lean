/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import PeakNesting.Refutation

/-!
# Ultra log-concavity fails for peak-nesting polynomials

The proofs are in `PeakNesting.Refutation`, which refutes Conjecture 3.14 of
[arXiv:2609.38084v1](https://arxiv.org/abs/2609.38084v1) from the definitions through graphs.
-/

public section

namespace UIG

/-- The coefficients of `Pnest_130(t)` are not ultra log-concave. -/
theorem not_ulc_Pnest_130 : ¬ CoeffsULC (Pnest 130) :=
  Refutation.not_ulc_Pnest_130

/-- The coefficients of `Pnest^c_139(t)` are not ultra log-concave. -/
theorem not_ulc_PnestC_139 : ¬ CoeffsULC (PnestC 139) :=
  Refutation.not_ulc_PnestC_139

/-- **Conjecture 3.14 of arXiv:2609.38084v1 is false.** -/
theorem not_conjecture_3_14 : ¬ Conjecture_3_14 := fun h =>
  not_ulc_Pnest_130 (h 130 (by norm_num)).1

end UIG
