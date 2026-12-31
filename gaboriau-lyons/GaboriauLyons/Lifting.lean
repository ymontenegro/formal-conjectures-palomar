/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Tower

@[expose] public section

/-!
# Lifting paths from `X` to `Γ`

At a point with trivial stabilizer, a connection in `X` lifts to a connection in the group.
-/

open MeasureTheory Set

namespace GaboriauLyons

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- `y` and `z` lift, from the root `x`, to vertices of `Γ` related by `R`. -/
def Lift (x : X) (R : Γ → Γ → Prop) (y z : X) : Prop :=
  (∀ u : Γ, y = u • x → ∃ v : Γ, z = v • x ∧ Relation.ReflTransGen R u v) ∧
    ∀ v : Γ, z = v • x → ∃ u : Γ, y = u • x ∧ Relation.ReflTransGen R v u

theorem Lift.of_eqvGen {x : X} {R : Γ → Γ → Prop} {r : X → X → Prop}
    (h : ∀ y z, r y z → Lift x R y z) {y z : X} (hyz : Relation.EqvGen r y z) : Lift x R y z := by
  induction hyz with
  | rel y z h' => exact h y z h'
  | refl y => exact ⟨fun u hu => ⟨u, hu, .refl⟩, fun u hu => ⟨u, hu, .refl⟩⟩
  | symm y z _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ h1 h2 =>
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨v, hv, p⟩ := h1.1 u hu
      obtain ⟨t, ht, q⟩ := h2.1 v hv
      exact ⟨t, ht, p.trans q⟩
    · obtain ⟨v, hv, p⟩ := h2.2 u hu
      obtain ⟨t, ht, q⟩ := h1.2 v hv
      exact ⟨t, ht, p.trans q⟩

/-- An open edge other than `(j, 1)` lifts in both directions. -/
theorem lift_edge {J : Type*} {γ : J → Γ} {O : J → Set X} {x : X} {j : J} {y z : X} (i : J)
    (hy : y ∈ O i) (hz : z = γ i • y) (hne : (i, y) ≠ (j, x)) :
    Lift x (fun u v => ∃ a, step γ u a = v ∧
      edge γ u a ∈ {e : J × Γ | e.2 • x ∈ O e.1 ∧ e ≠ (j, 1)}) y z := by
  have key : ∀ u : Γ, y = u • x → (i, u) ∈ {e : J × Γ | e.2 • x ∈ O e.1 ∧ e ≠ (j, 1)} := by
    rintro u rfl
    refine ⟨hy, fun h => hne ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  refine ⟨fun u hu => ⟨γ i * u, by rw [hz, hu, mul_smul], .single ⟨(i, true), ?_, ?_⟩⟩,
    fun v hv => ⟨(γ i)⁻¹ * v, ?_, .single ⟨(i, false), ?_, ?_⟩⟩⟩
  · simp [step]
  · simpa [edge] using key u hu
  · rw [mul_smul, ← hv, hz]; simp
  · simp [step]
  · have : y = ((γ i)⁻¹ * v) • x := by rw [mul_smul, ← hv, hz]; simp
    simpa [edge] using key _ this

/-- At a point with trivial stabilizer, an edge of level `0` whose ends are linked by `T` and the
other edges of `E` is not a bridge of the open graph. -/
theorem nonBridge_of_link {e : ℕ → Γ} {O : ℕ × ℕ → Set X} {E : ℕ → Set X}
    [MeasurableSpace X] {T : X ≃ᵐ X} (hE : ∀ c, E c ⊆ O (0, c))
    (hT : ∀ y, Connected (fun n j => O (n + 1, j)) (fun _ j => e j) y (T y))
    {x : X} (hx : ∀ g : Γ, g • x = x → g = 1) {c : ℕ} (h : Link T E e c x x (e c • x)) :
    NonBridge (fun q : ℕ × ℕ => e q.2) O (0, c) x := by
  have hl := Lift.of_eqvGen (x := x) (R := fun u v => ∃ a, step (fun q : ℕ × ℕ => e q.2) u a = v ∧
      edge (fun q : ℕ × ℕ => e q.2) u a ∈
        {q : (ℕ × ℕ) × Γ | q.2 • x ∈ O q.1 ∧ q ≠ ((0, c), 1)}) (fun y z hyz => ?_) h
  · obtain ⟨u, hu, p⟩ := hl.2 (e c) rfl
    obtain rfl := hx u hu.symm
    exact p
  · rcases hyz with rfl | ⟨i, hi, hz, hne⟩
    · refine Lift.of_eqvGen (fun y z hyz => ?_) (hT y)
      obtain ⟨n, j, hy, hz⟩ := hyz
      exact lift_edge (γ := fun q : ℕ × ℕ => e q.2) (n + 1, j) hy hz (by simp)
    · refine lift_edge (γ := fun q : ℕ × ℕ => e q.2) (0, i) (hE i hi) hz fun h => hne ?_
      simp only [Prod.mk.injEq, true_and] at h ⊢
      exact h

end GaboriauLyons
