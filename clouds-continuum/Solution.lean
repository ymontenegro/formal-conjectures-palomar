/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CloudsContinuum.Main
public import CloudsContinuum.Sharpness

/-!
# Three clouds cover the plane if and only if the continuum hypothesis holds

The proofs are in `CloudsContinuum.Main` and `CloudsContinuum.Sharpness`.
-/

public section

open Cardinal

namespace Clouds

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
          (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ].TFAE :=
  Proofs.komjath_schmerl n hn

/-- **Komjáth.** The continuum hypothesis holds if and only if three clouds cover the plane. -/
theorem komjath :
    𝔠 = ℵ₁ ↔ ∃ (a : Fin 3 → Plane) (C : Fin 3 → Set Plane),
      (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ :=
  Proofs.komjath

/-- The main theorem in every real normed space of finite dimension at least 2. For `ℝᴺ` this is due
to Desrochers. -/
theorem komjath_schmerl_general {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 < Module.finrank ℝ E) (n : ℕ) (hn : 1 ≤ n) :
    [𝔠 ≤ ℵ_ n,
      ∃ (a : Fin (n + 2) → E) (C : Fin (n + 2) → Set E),
        (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ,
      ∀ a : Fin (n + 2) → E, Function.Injective a → ¬ Collinear ℝ (Set.range a) →
        ∃ C : Fin (n + 2) → Set E,
          (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ].TFAE :=
  Proofs.komjath_schmerl_general hE n hn

/-- Finitely many clouds whose centers lie on one line do not cover the space. Thus the centers in
the third condition of the main theorem cannot be collinear. -/
theorem iUnion_ne_univ_of_collinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {ι : Type*} [Finite ι] (a : ι → E) (hcol : Collinear ℝ (Set.range a))
    (C : ι → Set E) (hC : ∀ i, IsCloud (a i) (C i)) :
    ⋃ i, C i ≠ Set.univ :=
  Proofs.iUnion_ne_univ_of_collinear a hcol C hC

/-- Two clouds never cover the space. -/
theorem two_clouds_ne_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (a : Fin 2 → E) (C : Fin 2 → Set E) (hC : ∀ i, IsCloud (a i) (C i)) :
    ⋃ i, C i ≠ Set.univ :=
  Proofs.two_clouds_ne_univ a C hC

end Clouds
