/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Signed counting of relators

An element of `Cells F` is a formal product of conjugates of relators. `boundary` evaluates it and
`charge n` counts, with sign, the occurrences of the `n`-th relator.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace Charges
variable {F : Type} [Group F]
abbrev Cells (F : Type) := FreeGroup (F × ℕ)

def boundary (R : ℕ → F) : Cells F →* F :=
  FreeGroup.lift fun p ↦ p.1 * R p.2 * p.1⁻¹

def charge (n : ℕ) : Cells F →* Multiplicative ℤ :=
  FreeGroup.lift fun p ↦ Multiplicative.ofAdd (if n = p.2 then 1 else 0)

def shift (g : F) : Cells F →* Cells F :=
  FreeGroup.map fun p ↦ (g * p.1, p.2)

theorem boundary_shift (R : ℕ → F) (g : F) (w : Cells F) :
    boundary R (shift g w) = g * boundary R w * g⁻¹ := by
  have h : (boundary R).comp (shift g) =
      (MulAut.conj g).toMonoidHom.comp (boundary R) := by
    ext p
    simp [boundary, shift, MulAut.conj_apply, mul_assoc]
  exact congrArg (fun f : Cells F →* F ↦ f w) h

theorem charge_shift (n : ℕ) (g : F) (w : Cells F) :
    charge n (shift g w) = charge n w := by
  have h : (charge n).comp (shift g) = (charge n : Cells F →* Multiplicative ℤ) := by
    ext p
    simp [charge, shift]
  exact congrArg (fun f : Cells F →* Multiplicative ℤ ↦ f w) h

def Divisible (k : ℕ → ℕ) (w : Cells F) : Prop :=
  ∀ n, (k n : ℤ) ∣ Multiplicative.toAdd (charge n w)

def certified (R : ℕ → F) (k : ℕ → ℕ) : Subgroup F where
  carrier := {x | ∃ w : Cells F, boundary R w = x ∧ Divisible k w}
  one_mem' := ⟨1, by simp, by intro n; simp⟩
  mul_mem' := by
    rintro x y ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    refine ⟨u * v, by simp, ?_⟩
    intro n
    simpa using dvd_add (hu n) (hv n)
  inv_mem' := by
    rintro x ⟨u, rfl, hu⟩
    refine ⟨u⁻¹, by simp, ?_⟩
    intro n
    simpa using dvd_neg.mpr (hu n)

instance certified_normal (R : ℕ → F) (k : ℕ → ℕ) : (certified R k).Normal where
  conj_mem := by
    rintro x ⟨w, rfl, hw⟩ g
    refine ⟨shift g w, boundary_shift R g w, ?_⟩
    intro n
    simpa [charge_shift] using hw n

def centralRelations (R : ℕ → F) (k : ℕ → ℕ) : Set F :=
  {x | (∃ i, x = R i ^ k i) ∨ ∃ i g, x = R i * g * (R i)⁻¹ * g⁻¹}

theorem centralRelations_certified (R : ℕ → F) (k : ℕ → ℕ) :
    centralRelations R k ⊆ certified R k := by
  rintro x (⟨i, rfl⟩ | ⟨i, g, rfl⟩)
  · refine ⟨FreeGroup.of (1, i) ^ k i, ?_, ?_⟩
    · simp [boundary]
    · intro n
      by_cases h : n = i
      · subst n; simp [charge]
      · simp [charge, h]
  · refine ⟨FreeGroup.of (1, i) * (FreeGroup.of (g, i))⁻¹, ?_, ?_⟩
    · simp [boundary, mul_assoc]
    · intro n
      simp [charge]

end Charges

end LacunaryHyperbolic
