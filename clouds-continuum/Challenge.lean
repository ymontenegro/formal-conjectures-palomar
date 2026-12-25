/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Three clouds cover the plane if and only if the continuum hypothesis holds

A *cloud* around a point `a` is a set that every line through `a` meets in finitely many points.
P. Komjáth, *Three clouds may cover the plane*, Ann. Pure Appl. Logic 109 (2001), proved that the
continuum hypothesis holds if and only if three clouds cover the plane, and that `2^ℵ₀ ≤ ℵ_n`
implies that `n + 2` clouds cover it. J. H. Schmerl, *How many clouds cover the plane?*, Fund. Math.
177 (2003), proved the converse for every `n ≥ 1`. The definition and the statements follow Schmerl
and S. Desrochers, *Clouds in Higher Dimensions*,
[arXiv:1910.06406](https://arxiv.org/abs/1910.06406), Theorems 1.1 and 1.3.

`𝔠` is the cardinal `2^ℵ₀` of the continuum, `ℵ₁` is the first uncountable cardinal, and `TFAE`
says that the statements of a list are equivalent.
-/

@[expose] public section

open Cardinal

namespace Clouds

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `C` is a cloud around `a`: every line through `a` meets `C` in a finite set. A line is an affine
subspace whose direction has dimension 1. -/
def IsCloud {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) (C : Set E) : Prop :=
  ∀ L : AffineSubspace ℝ E, a ∈ L → Module.finrank ℝ L.direction = 1 →
    ((L : Set E) ∩ C).Finite

/-- **Main theorem** (Komjáth, Schmerl). For `n ≥ 1` the following are equivalent:

1. `𝔠 ≤ ℵ_n`;
2. the plane is covered by `n + 2` clouds;
3. for any `n + 2` distinct points that are not all on one line, the plane is covered by clouds
   around these points.

In the second condition the centers are arbitrary, so they may coincide. For `n = 0` the third
condition is vacuous and the other two are false. -/
theorem komjath_schmerl (n : ℕ) (hn : 1 ≤ n) :
    [𝔠 ≤ ℵ_ n,
      ∃ (a : Fin (n + 2) → Plane) (C : Fin (n + 2) → Set Plane),
        (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ,
      ∀ a : Fin (n + 2) → Plane, Function.Injective a → ¬ Collinear ℝ (Set.range a) →
        ∃ C : Fin (n + 2) → Set Plane,
          (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ].TFAE := by
  sorry

/-- **Komjáth.** The continuum hypothesis holds if and only if three clouds cover the plane. -/
theorem komjath :
    𝔠 = ℵ₁ ↔ ∃ (a : Fin 3 → Plane) (C : Fin 3 → Set Plane),
      (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ := by
  sorry

/-- The main theorem in every real normed space of finite dimension at least 2. For `ℝᴺ` this is due
to Desrochers. -/
theorem komjath_schmerl_general {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 < Module.finrank ℝ E) (n : ℕ) (hn : 1 ≤ n) :
    [𝔠 ≤ ℵ_ n,
      ∃ (a : Fin (n + 2) → E) (C : Fin (n + 2) → Set E),
        (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ,
      ∀ a : Fin (n + 2) → E, Function.Injective a → ¬ Collinear ℝ (Set.range a) →
        ∃ C : Fin (n + 2) → Set E,
          (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ].TFAE := by
  sorry

/-- Finitely many clouds whose centers lie on one line do not cover the space. Thus the centers in
the third condition of the main theorem cannot be collinear. -/
theorem iUnion_ne_univ_of_collinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {ι : Type*} [Finite ι] (a : ι → E) (hcol : Collinear ℝ (Set.range a))
    (C : ι → Set E) (hC : ∀ i, IsCloud (a i) (C i)) :
    ⋃ i, C i ≠ Set.univ := by
  sorry

/-- Two clouds never cover the space. -/
theorem two_clouds_ne_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (a : Fin 2 → E) (C : Fin 2 → Set E) (hC : ∀ i, IsCloud (a i) (C i)) :
    ⋃ i, C i ≠ Set.univ := by
  sorry

end Clouds
