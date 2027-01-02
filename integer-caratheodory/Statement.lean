module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Teorema 1 de Cook, Fonlupt y Schrijver (1986) -/

@[expose] public section

noncomputable section
namespace CFS

variable {ι κ : Type*}

/-- Inclusión aditiva de la red de coordenadas enteras en el espacio real. -/
def realVec : (ι → ℤ) →+ (ι → ℝ) where
  toFun v j := v j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] theorem realVec_apply (v : ι → ℤ) (j : ι) : realVec v j = (v j : ℝ) := rfl

/-- Dimensión real del espacio generado por las columnas, incluso si son redundantes. -/
def coneDim (a : κ → ι → ℤ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (realVec ∘ a)))

variable [Fintype κ] (a : κ → ι → ℤ)

/-- El cono racional se da por sus generadores enteros. -/
def InRealCone (x : ι → ℝ) : Prop :=
  ∃ y : κ → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i • realVec (a i) = x

/-- El cono y su opuesto se cortan únicamente en cero. -/
def ConePointed : Prop :=
  ∀ x, InRealCone a x → InRealCone a (-x) → x = 0

/-- Se exige generación entera de todos los puntos de la red en el cono.
La familia puede contener ceros y no se pide minimalidad. -/
def IsHilbertBasis : Prop :=
  ∀ w : ι → ℤ, InRealCone a (realVec w) → ∃ y : κ → ℕ, ∑ i, y i • a i = w

/-- Cota clásica para el número de coeficientes no nulos. -/
def TheoremOne : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ι → ℤ),
    IsHilbertBasis a → ConePointed a → 0 < coneDim a →
    ∀ w : ι → ℤ, InRealCone a (realVec w) →
    ∃ y : κ → ℕ, (∑ i, y i • a i = w) ∧
      (Finset.univ.filter (fun i => y i ≠ 0)).card ≤ 2 * coneDim a - 1

end CFS
