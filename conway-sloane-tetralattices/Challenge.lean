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
# The Conway–Sloane tetralattice pairs

For real numbers `a₀, a₁, a₂, a₃ > 0`, Conway and Sloane (1992) defined two lattices `L₊` and `L₋`
of `ℝ⁴`, spanned by the columns of `diag(√a₀, √a₁, √a₂, √a₃) · T± / √12`. They proved that the two
lattices have the same number of vectors of each length, through a bijection that changes the sign
of one coordinate, and observed that they are isometric when two parameters coincide. They
conjectured that `L₊` and `L₋` are not isometric when `a₀ < a₁ < a₂ < a₃`. Cerviño and Hein (2011)
proved this conjecture.

The main theorem `conway_sloane` states the whole picture for arbitrary positive parameters, as
in Theorem 4.2 of Nilsson, Rowlett and Rydell (2022): equal lengths with multiplicity, and
isometry exactly when two parameters coincide, both for isometries of the lattices as metric
spaces and for linear isometries of `ℝ⁴`. The other theorems give the version for Gram matrices,
the consequence for flat tori with the quotient distance, and the pair of Schiemann (1990), which
is the case `a = (1, 7, 13, 19)`.

The condition `Function.Injective a` means that the four parameters are pairwise distinct.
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

/-- `L₊` and `L₋` are full lattices of `ℝ⁴`: discrete subgroups that span `ℝ⁴`. -/
theorem isZLattice (s : ℤ) (hs : s = 1 ∨ s = -1) (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ _ : DiscreteTopology (L s a), IsZLattice ℝ (L s a) := by
  sorry

/-- **Main theorem.** Let `a₀, a₁, a₂, a₃` be positive real numbers.
* There is a bijection `L₊ → L₋` preserving the norm. For every `r`, the vectors of norm `r` in
  `L₊` and in `L₋` form finite sets of the same cardinality.
* `L₊` and `L₋` are isometric as metric spaces if and only if two parameters coincide.
* A linear isometry of `ℝ⁴` maps `L₊` onto `L₋` if and only if two parameters coincide.

Non-isometry for `a₀ < a₁ < a₂ < a₃` is the conjecture of Conway and Sloane, proved by Cerviño and
Hein. -/
theorem conway_sloane (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    (∃ e : L 1 a ≃ L (-1) a, ∀ x,
      ‖(e x : EuclideanSpace ℝ (Fin 4))‖ = ‖(x : EuclideanSpace ℝ (Fin 4))‖) ∧
    (∀ r : ℝ, {x : EuclideanSpace ℝ (Fin 4) | x ∈ L 1 a ∧ ‖x‖ = r}.Finite ∧
      {x : EuclideanSpace ℝ (Fin 4) | x ∈ L (-1) a ∧ ‖x‖ = r}.Finite ∧
      {x : EuclideanSpace ℝ (Fin 4) | x ∈ L 1 a ∧ ‖x‖ = r}.ncard =
        {x : EuclideanSpace ℝ (Fin 4) | x ∈ L (-1) a ∧ ‖x‖ = r}.ncard) ∧
    (Nonempty (L 1 a ≃ᵢ L (-1) a) ↔ ¬ Function.Injective a) ∧
    ((∃ g : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      g '' (L 1 a : Set (EuclideanSpace ℝ (Fin 4))) = L (-1) a) ↔ ¬ Function.Injective a) := by
  sorry

/-- The bijection of Conway and Sloane preserves the absolute value of every coordinate. -/
theorem exists_equiv_abs (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ e : L 1 a ≃ L (-1) a, ∀ x i,
      |(e x : EuclideanSpace ℝ (Fin 4)) i| = |(x : EuclideanSpace ℝ (Fin 4)) i| := by
  sorry

/-- **Gram matrices.** The Gram matrices of `L₊` and `L₋` are not equivalent over `ℤ` if and only
if the four parameters are pairwise distinct. -/
theorem cervino_hein (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    (¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧
      (U.map (Int.cast : ℤ → ℝ))ᵀ * gram 1 a * U.map (Int.cast : ℤ → ℝ) = gram (-1) a) ↔
    Function.Injective a := by
  sorry

/-- Two quotients `V/Λ₁` and `V/Λ₂` of a finite-dimensional real inner product space by discrete
subgroups, with the quotient distance, are isometric as metric spaces if and only if a linear
isometry of `V` maps `Λ₁` onto `Λ₂`. -/
theorem quotient_isometric_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (Λ₁ Λ₂ : Submodule ℤ V) [DiscreteTopology Λ₁]
    [DiscreteTopology Λ₂] :
    Nonempty ((V ⧸ Λ₁) ≃ᵢ (V ⧸ Λ₂)) ↔ ∃ g : V ≃ₗᵢ[ℝ] V, g '' (Λ₁ : Set V) = Λ₂ := by
  sorry

/-- **Flat tori.** The flat tori `ℝ⁴/L₊` and `ℝ⁴/L₋`, with the quotient distance, are isometric
as metric spaces if and only if two parameters coincide. -/
theorem flat_tori_isometric_iff (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    Nonempty ((EuclideanSpace ℝ (Fin 4) ⧸ L 1 a) ≃ᵢ (EuclideanSpace ℝ (Fin 4) ⧸ L (-1) a)) ↔
    ¬ Function.Injective a := by
  sorry

/-- **Schiemann (1990).** The forms `S₁` and `S₂` represent every integer the same number of
times, through a bijection of `ℤ⁴`. -/
theorem schiemann_same_representations :
    ∃ e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ), ∀ x, e x ⬝ᵥ S₂ *ᵥ e x = x ⬝ᵥ S₁ *ᵥ x := by
  sorry

/-- **Schiemann (1990).** The forms `S₁` and `S₂` are not equivalent over `ℤ`. -/
theorem schiemann_not_equivalent :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧ Uᵀ * S₁ * U = S₂ := by
  sorry

end ConwaySloane
