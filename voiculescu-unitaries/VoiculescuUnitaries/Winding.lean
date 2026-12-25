/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic

/-!
# Winding numbers of loops in `ℂ ∖ {0}`

The winding number is defined through lifts to the exponential map. Its invariance under free
homotopy is proved by lifting the whole square.
-/

@[expose] public section

open Complex
open scoped unitInterval

namespace VoiculescuUnitaries

/-- The loop `γ` has winding number `k`: there is a continuous `θ` with `γ = exp ∘ θ` and
`θ 1 - θ 0 = 2πik`. -/
def HasWinding (γ : I → ℂ) (k : ℤ) : Prop :=
  ∃ θ : C(I, ℂ), (∀ t, exp (θ t) = γ t) ∧ θ 1 - θ 0 = k * (2 * Real.pi * Complex.I)

/-- A continuous function `g` with `exp ∘ g = 1` on a connected space is constant. -/
theorem eq_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℂ}
    (hg : Continuous g) (h : ∀ x, exp (g x) = 1) (x y : X) : g x = g y := by
  have := Complex.isCoveringMap_exp.eq_of_comp_eq hg (continuous_const (y := g y))
    (by funext z; simp [h]) y rfl
  exact congrFun this x

theorem HasWinding.unique {γ : I → ℂ} {k l : ℤ} (hk : HasWinding γ k) (hl : HasWinding γ l) :
    k = l := by
  obtain ⟨θ, h, hθ⟩ := hk
  obtain ⟨η, h', hη⟩ := hl
  have := eq_of_exp_eq_one (g := fun t ↦ θ t - η t) (by fun_prop)
    (fun t ↦ by rw [exp_sub, h, h', div_self]; rw [← h]; exact exp_ne_zero _) 1 0
  have e : (k : ℂ) * (2 * Real.pi * Complex.I) = l * (2 * Real.pi * Complex.I) := by
    rw [← hθ, ← hη]; linear_combination this
  exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero e

/-- Invariance under free homotopy: the two extreme loops have a winding number, and it is the
same. -/
theorem exists_hasWinding_of_homotopy (F : C(I × I, ℂ)) (h0 : ∀ p, F p ≠ 0)
    (hloop : ∀ s, F (s, 0) = F (s, 1)) :
    ∃ k : ℤ, HasWinding (fun t ↦ F (0, t)) k ∧ HasWinding (fun t ↦ F (1, t)) k := by
  let H : C(I × I, {z : ℂ // z ≠ 0}) := ⟨fun p ↦ ⟨F p, h0 p⟩, by fun_prop⟩
  obtain ⟨f, hf, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    (H.comp ⟨fun t ↦ (0, t), by fun_prop⟩) (log (F (0, 0))) (Subtype.ext (exp_log (h0 _)).symm)
  have H0 : ∀ a, H (0, a) = ⟨exp (f a), exp_ne_zero _⟩ := fun a ↦ (congrFun hf a).symm
  let G : C(I × I, ℂ) := Complex.isCoveringMap_exp.liftHomotopy H f H0
  have hG := Complex.isCoveringMap_exp.liftHomotopy_lifts H f H0
  have hG' : ∀ p, exp (G p) = F p := fun p ↦ congrArg Subtype.val (congrFun hG p)
  have h1 : ∀ s : I, exp (G (s, 1) - G (s, 0)) = 1 := fun s ↦ by
    rw [exp_sub, hG', hG', hloop, div_self (h0 _)]
  have hc := eq_of_exp_eq_one (g := fun s : I ↦ G (s, 1) - G (s, 0)) (by fun_prop) h1 1 0
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (h1 0)
  exact ⟨k, ⟨⟨fun t ↦ G (0, t), by fun_prop⟩, fun t ↦ hG' _, hk⟩,
    ⟨⟨fun t ↦ G (1, t), by fun_prop⟩, fun t ↦ hG' _, hc.trans hk⟩⟩

end VoiculescuUnitaries
