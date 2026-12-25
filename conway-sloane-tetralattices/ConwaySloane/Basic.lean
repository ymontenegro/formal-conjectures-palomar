/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Definitions

The definitions used in `Challenge.lean`, which repeats them verbatim.
-/

@[expose] public section

open Matrix

namespace ConwaySloane

/-- The integer matrices `T₊ = T 1` and `T₋ = T (-1)` of Conway and Sloane. -/
def T (s : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3 * s, 1, 1, 1; -1, 3 * s, -1, 1; -1, 1, 3 * s, -1; -1, -1, 1, 3 * s]

/-- The lattice `L₊ = L 1 a` or `L₋ = L (-1) a` of `ℝ⁴`, for parameters `a = (a₀, a₁, a₂, a₃)`:
the subgroup spanned by the columns of `diag(√a₀, √a₁, √a₂, √a₃) · T s / √12`. -/
noncomputable def L (s : ℤ) (a : Fin 4 → ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℤ
    (Set.range fun j : Fin 4 => WithLp.toLp 2 fun i : Fin 4 => √(a i) * (T s i j : ℝ) / √12)

/-- The Gram matrix `T sᵀ · diag(a) · T s` of the generators of `L s a`, without the factor
`1/12`. -/
def gram (s : ℤ) (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((T s).map (Int.cast : ℤ → ℝ))ᵀ * Matrix.diagonal a * (T s).map (Int.cast : ℤ → ℝ)

/-- The first quadratic form of Schiemann, of determinant `1729`. -/
def S₁ : Matrix (Fin 4) (Fin 4) ℤ := !![4, 2, 0, 1; 2, 8, 3, 1; 0, 3, 10, 5; 1, 1, 5, 10]

/-- The second quadratic form of Schiemann, of determinant `1729`. -/
def S₂ : Matrix (Fin 4) (Fin 4) ℤ := !![4, 0, 1, 1; 0, 8, 1, -4; 1, 1, 8, 2; 1, -4, 2, 10]

end ConwaySloane
