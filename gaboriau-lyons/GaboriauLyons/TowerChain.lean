/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.TowerStep

@[expose] public section

/-!
# The chain of bases of the tower, by recursion
-/

open MeasureTheory Set
open scoped ENNReal

namespace GaboriauLyons

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- `Y n` is the base after `n` steps, and `U n h` is the average of `h` over the classes, of size
`2 ^ n`. -/
structure TowerChain [m0 : MeasurableSpace X] (μ : Measure X) (ℬ : ℕ → MeasurableSpace X)
    (O : ℕ → ℕ → Set X) (γ : ℕ → ℕ → Γ) (D : ℕ → Set X) (Y : ℕ → Set X)
    (U : ℕ → (X → ℝ) → X → ℝ) (φ ψ : ℕ → X → X) : Prop where
  Y0 : Y 0 = univ
  U0 : ∀ h, U 0 h = h
  US : ∀ n h y, U (n + 1) h y = (U n h y + U n h (φ n y)) / 2
  isStep : ∀ n, IsTowerStep μ (ℬ (n + 1)) (O n) (γ n) (Y n) (U n ((D n).indicator fun _ => 1))
    (φ n) (ψ n) (Y (n + 1))

theorem exists_towerChain [m0 : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ)
    {ℬ : ℕ → MeasurableSpace X} (hmono : Monotone ℬ) (hle : ∀ n, ℬ n ≤ m0)
    (hinv : ∀ n (g : Γ) s, MeasurableSet[ℬ n] s → MeasurableSet[ℬ n] ((g • ·) ⁻¹' s))
    {f : X → ℝ} (hf : Measurable[ℬ 0] f) (hf0 : ∀ c, μ (f ⁻¹' {c}) = 0)
    {O : ℕ → ℕ → Set X} {γ : ℕ → ℕ → Γ} (hst : ∀ n, Stage μ (ℬ n) (ℬ (n + 1)) (O n) (γ n))
    {D : ℕ → Set X} (hD : ∀ n, MeasurableSet[ℬ n] (D n)) :
    ∃ Y U φ ψ, TowerChain μ ℬ O γ D Y U φ ψ := by
  classical
  let Good : ℕ → Set X × ((X → ℝ) → X → ℝ) → Prop := fun n s =>
    MeasurableSet[ℬ n] s.1 ∧ μ s.1 ≠ 0 ∧ ∀ m ≥ n, ∀ h, Measurable[ℬ m] h → Measurable[ℬ m] (s.2 h)
  have step : ∀ n s, ∃ r : (X → X) × (X → X) × Set X, Good n s →
      IsTowerStep μ (ℬ (n + 1)) (O n) (γ n) s.1 (s.2 ((D n).indicator fun _ => 1))
        r.1 r.2.1 r.2.2 := by
    intro n s
    by_cases h : Good n s
    · have hh : Measurable[ℬ n] (s.2 ((D n).indicator fun _ => 1)) :=
        h.2.2 n le_rfl _ ((@measurable_const _ _ _ (ℬ n) (1 : ℝ)).indicator (hD n))
      obtain ⟨φ, ψ, Y', hp⟩ := exists_towerStep (m0 := m0) hmp (hle n) (hle (n + 1)) (hinv (n + 1))
        (hf.mono (hmono (Nat.zero_le n)) le_rfl) hf0 (hst n) h.1 h.2.1 hh
      exact ⟨(φ, ψ, Y'), fun _ => hp⟩
    · exact ⟨(id, id, ∅), fun h' => (h h').elim⟩
  choose r hr using step
  let s : ℕ → Set X × ((X → ℝ) → X → ℝ) := fun n => Nat.rec (univ, fun h => h)
    (fun n s => ((r n s).2.2, fun h y => (s.2 h y + s.2 h ((r n s).1 y)) / 2)) n
  have good : ∀ n, Good n (s n) := by
    intro n
    induction n with
    | zero => exact ⟨@MeasurableSet.univ _ (ℬ 0), by simp [s], fun _ _ h hh => hh⟩
    | succ n ih =>
      have hp := hr n (s n) ih
      refine ⟨hp.mY', ?_, fun m hm h hh => ?_⟩
      · change μ (r n (s n)).2.2 ≠ 0
        rw [hp.half]
        exact (ENNReal.half_pos ih.2.1).ne'
      · have h1 := ih.2.2 m (Nat.le_of_succ_le hm) h hh
        have h2 := hp.mφ (ℬ m) (hmono hm) (hinv m)
        have h4 : Measurable[ℬ m] fun y => (s n).2 h ((r n (s n)).1 y) :=
          @Measurable.comp _ _ _ (ℬ m) (ℬ m) _ _ _ h1 h2
        have h3 : Measurable[ℬ m] fun y => (s n).2 h y + (s n).2 h ((r n (s n)).1 y) := h1.add h4
        exact h3.div_const 2
  exact ⟨fun n => (s n).1, fun n => (s n).2, fun n => (r n (s n)).1, fun n => (r n (s n)).2.1,
    rfl, fun _ => rfl, fun _ _ _ => rfl, fun n => hr n (s n) (good n)⟩

end GaboriauLyons
