/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Schiemann

/-!
# The Conway–Sloane tetralattice pairs

The statements of `Challenge.lean`, with proofs from the library `ConwaySloane`.
-/

public section

open Matrix

namespace ConwaySloane

/-- `L₊` and `L₋` are full lattices of `ℝ⁴`: discrete subgroups that span `ℝ⁴`. -/
theorem isZLattice (s : ℤ) (hs : s = 1 ∨ s = -1) (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ _ : DiscreteTopology (L s a), IsZLattice ℝ (L s a) :=
  exists_isZLattice hs ha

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
      g '' (L 1 a : Set (EuclideanSpace ℝ (Fin 4))) = L (-1) a) ↔ ¬ Function.Injective a) :=
  conway_sloane_main ha

/-- The bijection of Conway and Sloane preserves the absolute value of every coordinate. -/
theorem exists_equiv_abs (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ e : L 1 a ≃ L (-1) a, ∀ x i,
      |(e x : EuclideanSpace ℝ (Fin 4)) i| = |(x : EuclideanSpace ℝ (Fin 4)) i| :=
  exists_equiv_abs_coord ha

/-- **Gram matrices.** The Gram matrices of `L₊` and `L₋` are not equivalent over `ℤ` if and only
if the four parameters are pairwise distinct. -/
theorem cervino_hein (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    (¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧
      (U.map (Int.cast : ℤ → ℝ))ᵀ * gram 1 a * U.map (Int.cast : ℤ → ℝ) = gram (-1) a) ↔
    Function.Injective a :=
  gram_equiv_iff a ha

/-- Two quotients `V/Λ₁` and `V/Λ₂` of a finite-dimensional real inner product space by discrete
subgroups, with the quotient distance, are isometric as metric spaces if and only if a linear
isometry of `V` maps `Λ₁` onto `Λ₂`. -/
theorem quotient_isometric_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (Λ₁ Λ₂ : Submodule ℤ V) [DiscreteTopology Λ₁]
    [DiscreteTopology Λ₂] :
    Nonempty ((V ⧸ Λ₁) ≃ᵢ (V ⧸ Λ₂)) ↔ ∃ g : V ≃ₗᵢ[ℝ] V, g '' (Λ₁ : Set V) = Λ₂ :=
  torus_isometric_iff Λ₁ Λ₂

/-- **Flat tori.** The flat tori `ℝ⁴/L₊` and `ℝ⁴/L₋`, with the quotient distance, are isometric
as metric spaces if and only if two parameters coincide. -/
theorem flat_tori_isometric_iff (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    Nonempty ((EuclideanSpace ℝ (Fin 4) ⧸ L 1 a) ≃ᵢ (EuclideanSpace ℝ (Fin 4) ⧸ L (-1) a)) ↔
    ¬ Function.Injective a :=
  isometric_tori_iff ha

/-- **Schiemann (1990).** The forms `S₁` and `S₂` represent every integer the same number of
times, through a bijection of `ℤ⁴`. -/
theorem schiemann_same_representations :
    ∃ e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ), ∀ x, e x ⬝ᵥ S₂ *ᵥ e x = x ⬝ᵥ S₁ *ᵥ x :=
  S_same_representations

/-- **Schiemann (1990).** The forms `S₁` and `S₂` are not equivalent over `ℤ`. -/
theorem schiemann_not_equivalent :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧ Uᵀ * S₁ * U = S₂ :=
  S_not_equivalent

end ConwaySloane
