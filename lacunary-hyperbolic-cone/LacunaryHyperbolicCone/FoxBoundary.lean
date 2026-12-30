/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.CayleyCells
public import LacunaryHyperbolicCone.Charge

@[expose] public section

/-!
# Boundaries of formal products of relators

The abelianized boundary, given by Fox calculus, of an element of `Cells` is the signed sum of the
cycles of its cells in the Cayley graph of H.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace CellGeometry
open Relators Charges Group

variable {R : ℕ → Word} (hR : ClassicalData R)

/-- The projection F → H. -/
def pr : FreeGroup (Fin 2) →* HH hR := (Pres R hR).mkQuot

theorem ev_toWord (g : FreeGroup (Fin 2)) : ev (sg hR) g.toWord = pr hR g := by
  rw [ev_eq, GraphicalPresentation.evalGroup_def, evalWord_mk, FreeGroup.mk_toWord]; rfl

/-- Fox coefficient of an element of F read from `x`. -/
def fox (e : HH hR × Fin 2) (x : HH hR) (g : FreeGroup (Fin 2)) : ℤ := net (sg hR) e x g.toWord

theorem fox_mk (e) (x) (w : Word) : fox hR e x (FreeGroup.mk w) = net (sg hR) e x w :=
  net_mk _ _ _ FreeGroup.mk_toWord

theorem fox_mul (e) (x) (g h : FreeGroup (Fin 2)) :
    fox hR e x (g * h) = fox hR e x g + fox hR e (x * pr hR g) h := by
  have h1 : g * h = FreeGroup.mk (g.toWord ++ h.toWord) := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  rw [h1, fox_mk, net_append, ev_toWord]; rfl

@[simp] theorem fox_one (e) (x) : fox hR e x 1 = 0 := by simp [fox, net]

theorem pr_rel (n : ℕ) : pr hR (FreeGroup.mk (R n)) = 1 := by
  have hv := (cells hR).fw_ev (1, n) (0 : ZMod (rho R n)) (rho R n)
  have hw : (cells hR).fw (1, n) (0 : ZMod (rho R n)) (rho R n) = R n := fw_rel hR (1, n)
  rw [hw] at hv
  have h0 : (0 : ZMod (rho R n)) + ((rho R n : ℕ) : ZMod (rho R n)) = 0 := by simp
  have hv' : cv hR (1, n) 0 * ev (sg hR) (R n) = cv hR (1, n) 0 := by
    refine hv.trans ?_
    exact congrArg (cv hR (1, n)) h0
  rw [← ev_toWord, ev_mk (sg hR) (FreeGroup.mk_toWord (x := FreeGroup.mk (R n)))]
  simpa using hv'

theorem cv_zero (c : HH hR × ℕ) : cv hR c 0 = c.1 := by
  have : (Pres R hR).embedVertex c.2 (0 : ZMod (rho R c.2)) (0 : ZMod (rho R c.2)) = 1 :=
    (Pres R hR).embedVertex_self c.2 _
  rw [cv, this, mul_one]

/-- Cells counted with sign, according to their translate in H. -/
def tr : Cells (FreeGroup (Fin 2)) →* Multiplicative ((HH hR × ℕ) →₀ ℤ) :=
  FreeGroup.lift fun p ↦ Multiplicative.ofAdd (Finsupp.single (pr hR p.1, p.2) 1)

def bd : Cells (FreeGroup (Fin 2)) →* FreeGroup (Fin 2) := boundary fun i ↦ FreeGroup.mk (R i)

theorem pr_bd (w) : pr hR (bd (R := R) w) = 1 := by
  have : (pr hR).comp (bd (R := R)) = 1 := by
    ext p
    simp only [MonoidHom.comp_apply, bd, boundary, FreeGroup.lift_apply_of, map_mul, map_inv, pr_rel]
    simp
  exact congrArg (fun f : Cells (FreeGroup (Fin 2)) →* HH hR ↦ f w) this

/-- The abelianized boundary is the signed sum of the cycles. -/
theorem fox_bd (e) (w) : fox hR e 1 (bd (R := R) w) =
    ((tr hR w).toAdd).sum fun c m ↦ m * net (sg hR) e c.1 (R c.2) := by
  let F : ((HH hR × ℕ) →₀ ℤ) →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun c : HH hR × ℕ ↦ net (sg hR) e c.1 (R c.2)
  let φ : Cells (FreeGroup (Fin 2)) →* Multiplicative ℤ :=
    { toFun := fun w ↦ Multiplicative.ofAdd (fox hR e 1 (bd (R := R) w))
      map_one' := by simp
      map_mul' := fun u v ↦ by rw [map_mul, fox_mul, pr_bd, mul_one]; rfl }
  have h : φ = (AddMonoidHom.toMultiplicative F.toAddMonoidHom).comp (tr hR) := by
    ext ⟨g, n⟩
    have h1 : fox hR e 1 (g * FreeGroup.mk (R n) * g⁻¹) = net (sg hR) e (pr hR g) (R n) := by
      have h2 := fox_mul hR e 1 g g⁻¹
      rw [mul_inv_cancel, fox_one, one_mul] at h2
      rw [fox_mul, fox_mul, map_mul, pr_rel, one_mul, mul_one, one_mul, fox_mk]
      omega
    simp only [φ, F, tr, bd, boundary, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of, h1]
    simp
  have := congrArg (fun f : Cells (FreeGroup (Fin 2)) →* Multiplicative ℤ ↦ (f w).toAdd) h
  simpa [φ, F, Finsupp.linearCombination_apply, smul_eq_mul] using this

end CellGeometry

end LacunaryHyperbolic
