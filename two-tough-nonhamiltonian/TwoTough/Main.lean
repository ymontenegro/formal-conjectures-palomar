/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoTough.Paths
public import TwoTough.Components
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The examples and Corollary 5
-/

public section

namespace Toughness.Impl

/-- `G(L, u, v, ℓ, m)` has `ℓ + 8m` vertices. -/
theorem card_vert (l m : ℕ) : Fintype.card (Vert l m) = l + 8 * m := by
  simp [mul_comm]

/-- Corollary 5. Take `m = 2ℓ + 3` and `ℓ` large: the toughness is `(9ℓ + 12) / (4ℓ + 7)`. -/
theorem exists_tough_nontraceable (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      3 ≤ Fintype.card V ∧ IsTough G (9 / 4 - ε) ∧
        ¬ ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 < n * ε := by rwa [div_lt_iff₀ hε] at hn
  refine ⟨Vert (n + 2) (2 * (n + 2) + 3), inferInstance, inferInstance, bbv _ _,
    by rw [card_vert]; omega, ?_, bbv_nontraceable le_rfl⟩
  refine isTough_mono (bbv_tough (by omega)) ?_
  push_cast
  have hpos : (0 : ℝ) < 2 * (2 * (n + 2) + 3) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Remark 1: a 2-tough graph on 42 vertices without a Hamilton cycle. -/
theorem bbv_two_five : Fintype.card (Vert 2 5) = 42 ∧ IsTough (bbv 2 5) 2 ∧
    ¬ (bbv 2 5).IsHamiltonian :=
  ⟨card_vert 2 5, isTough_mono (bbv_tough (l := 2) (m := 5) le_rfl) (by norm_num),
    bbv_nonhamiltonian (by norm_num) (by norm_num)⟩

/-- Remark 1: a 2-tough graph on 58 vertices without a Hamilton path. -/
theorem bbv_two_seven : Fintype.card (Vert 2 7) = 58 ∧ IsTough (bbv 2 7) 2 ∧
    ¬ ∃ (a b : Vert 2 7) (p : (bbv 2 7).Walk a b), p.IsHamiltonian :=
  ⟨card_vert 2 7, isTough_mono (bbv_tough (l := 2) (m := 7) le_rfl) (by norm_num),
    bbv_nontraceable (by norm_num)⟩

end Toughness.Impl
