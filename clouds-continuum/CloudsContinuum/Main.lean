/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CloudsContinuum.Cover
public import CloudsContinuum.Converse

/-!
# Clouds and the size of the continuum
-/

@[expose] public section

open Cardinal Module

universe u

namespace Clouds.Proofs

/-- The inequality `𝔠 ≤ ℵ_n` does not depend on the universe. -/
lemma continuum_le_aleph_univ (n : ℕ) :
    (𝔠 : Cardinal.{u}) ≤ ℵ_ n ↔ (𝔠 : Cardinal.{0}) ≤ ℵ_ n := by
  have h := lift_le.{u} (a := (𝔠 : Cardinal.{0})) (b := ℵ_ n)
  rwa [lift_continuum, lift_aleph, Ordinal.lift_natCast] at h

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mk_le_continuum (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : #E ≤ 𝔠 := by
  rw [mk_congr (finBasis ℝ E).equivFun.toEquiv, ← power_def, mk_fin, mk_real, power_natCast]
  exact power_nat_le aleph0_le_continuum

/-- In dimension at least 2 there are `n + 2` distinct noncollinear points, if `n ≥ 1`. -/
lemma exists_centers (hE : 1 < finrank ℝ E) (n : ℕ) (hn : 1 ≤ n) :
    ∃ a : Fin (n + 2) → E, Function.Injective a ∧ ¬ Collinear ℝ (Set.range a) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_finrank hE hu
  rw [LinearIndependent.pair_iff] at hv
  refine ⟨fun i => if i.1 = 0 then v else (i.1 : ℝ) • u, ?_, ?_⟩
  · have h0 : ∀ r : ℝ, v ≠ r • u := by
      intro r h
      have := hv r (-1) (by rw [← h]; module)
      norm_num at this
    intro i j hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp only [hi, hj, ite_true, ite_false] at hij
    · exact Fin.ext (hi.trans hj.symm)
    · exact absurd hij (h0 _)
    · exact absurd hij.symm (h0 _)
    · exact Fin.ext (by exact_mod_cast smul_left_injective ℝ hu hij)
  · intro hcol
    have h1 : u ∈ Set.range fun i : Fin (n + 2) => if i.1 = 0 then v else (i.1 : ℝ) • u :=
      ⟨⟨1, by omega⟩, by simp⟩
    obtain ⟨w, hw⟩ := (collinear_iff_of_mem h1).1 hcol
    obtain ⟨r, hr⟩ := hw ((2 : ℝ) • u) ⟨⟨2, by omega⟩, by simp⟩
    obtain ⟨s, hs⟩ := hw v ⟨⟨0, by omega⟩, by simp⟩
    rw [vadd_eq_add] at hr hs
    have hr' : u = r • w := by
      have : u = (2 : ℝ) • u - u := by module
      rw [this, hr]; module
    have h2 : (s + r) • u + (-r) • v = s • (u - r • w) := by rw [hs]; module
    have := hv (s + r) (-r) (by rw [h2, sub_eq_zero.2 hr', smul_zero])
    have hr0 : r = 0 := by linarith [this.2]
    exact hu (by rw [hr', hr0, zero_smul])

/-- The theorem in a real normed space of finite dimension at least 2 (Desrochers). -/
theorem komjath_schmerl_general [FiniteDimensional ℝ E] (hE : 1 < finrank ℝ E) (n : ℕ) (hn : 1 ≤ n) :
    [𝔠 ≤ ℵ_ n,
      ∃ (a : Fin (n + 2) → E) (C : Fin (n + 2) → Set E),
        (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ,
      ∀ a : Fin (n + 2) → E, Function.Injective a → ¬ Collinear ℝ (Set.range a) →
        ∃ C : Fin (n + 2) → Set E,
          (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ].TFAE := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Infinite E := Module.Free.infinite ℝ E
  tfae_have 1 → 3 := fun h a ha hcol =>
    exists_clouds_of_le_aleph n ((mk_le_continuum E).trans ((continuum_le_aleph_univ n).1 h)) a ha hcol
  tfae_have 3 → 2 := fun h => by
    obtain ⟨a, ha, hcol⟩ := exists_centers hE n hn
    exact ⟨a, h a ha hcol⟩
  tfae_have 2 → 1 := fun ⟨a, C, hC, hcov⟩ =>
    (continuum_le_aleph_univ n).2 (continuum_le_aleph_of_clouds n a C hC hcov)
  tfae_finish

end General

/-- Komjáth and Schmerl: `𝔠 ≤ ℵ_n` iff `n + 2` clouds cover the plane. -/
theorem komjath_schmerl (n : ℕ) (hn : 1 ≤ n) :
    [𝔠 ≤ ℵ_ n,
      ∃ (a : Fin (n + 2) → Plane) (C : Fin (n + 2) → Set Plane),
        (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ,
      ∀ a : Fin (n + 2) → Plane, Function.Injective a → ¬ Collinear ℝ (Set.range a) →
        ∃ C : Fin (n + 2) → Set Plane,
          (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ].TFAE :=
  komjath_schmerl_general (E := Plane) (by simp) n hn

/-- Komjáth: the continuum hypothesis holds iff three clouds cover the plane. -/
theorem komjath :
    𝔠 = ℵ₁ ↔ ∃ (a : Fin 3 → Plane) (C : Fin 3 → Set Plane),
      (∀ i, IsCloud (a i) (C i)) ∧ ⋃ i, C i = Set.univ := by
  have h := (komjath_schmerl 1 le_rfl).out 1 2
  rw [Nat.cast_one] at h
  exact ⟨fun hc => h.1 hc.le, fun hc => le_antisymm (h.2 hc) aleph_one_le_continuum⟩

end Clouds.Proofs
