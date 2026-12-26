/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Main

/-!
# The pair of Schiemann

The case `a = (1, 7, 13, 19)`. After integral changes of basis `V₁` and `V₂`, the matrices
`gram (-1) a` and `gram 1 a`, which omit the factor `1/12`, become `12 S₁` and `12 S₂`. Hence `S₁`
is a Gram matrix of `L₋` and `S₂` one of `L₊`.
-/

@[expose] public section

open Matrix

namespace ConwaySloane

/-- The parameters of the pair of Schiemann. -/
def aS : Fin 4 → ℝ := ![1, 7, 13, 19]

lemma aS_pos : ∀ i, 0 < aS i := by
  intro i; fin_cases i <;> simp [aS]

lemma aS_injective : Function.Injective aS := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [aS] at h)

/-- `T s` as a bijection between `ℤ⁴` and the lattice. -/
noncomputable def TEquiv {s : ℤ} (hs : s = 1 ∨ s = -1) : (Fin 4 → ℤ) ≃ {v // Mem s v} :=
  Equiv.ofBijective (fun x => ⟨T s *ᵥ x, (mem_iff hs _).2 ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => T_injective hs (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      obtain ⟨x, rfl⟩ := (mem_iff hs v).1 hv
      exact ⟨x, rfl⟩⟩

/-- Conway and Sloane: a bijection `T₊ ℤ⁴ → T₋ ℤ⁴` preserves the absolute values of the
coordinates. -/
theorem exists_equiv_abs_int :
    ∃ e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ), ∀ x i, |(T (-1) *ᵥ e x) i| = |(T 1 *ᵥ x) i| := by
  refine ⟨(TEquiv (Or.inl rfl)).trans (ΨEquiv.trans (TEquiv (Or.inr rfl)).symm), fun x i => ?_⟩
  have h : ∀ v, T (-1) *ᵥ (TEquiv (Or.inr rfl)).symm v = v := fun v =>
    congrArg Subtype.val ((TEquiv (Or.inr rfl)).apply_symm_apply v)
  simp only [Equiv.trans_apply, h]
  exact abs_Ψ _ i

/-- Change of basis from `L₋` to `S₁`. -/
def V₁ : Matrix (Fin 4) (Fin 4) ℤ := !![-1, -1, -1, 1; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- Change of basis from `L₊` to `S₂`. -/
def V₂ : Matrix (Fin 4) (Fin 4) ℤ := !![-1, -1, 0, 2; 0, 0, 1, 1; 0, -1, 0, 1; 0, 0, 0, 1]

lemma V₁_det : IsUnit V₁.det := by
  rw [show V₁.det = 1 by decide +kernel]; exact isUnit_one

lemma V₂_det : IsUnit V₂.det := by
  rw [show V₂.det = -1 by decide +kernel]; exact isUnit_one.neg

lemma G_eq_map (M : Matrix (Fin 4) (Fin 4) ℤ) :
    G aS M = (Mᵀ * diagonal ![1, 7, 13, 19] * M).map (Int.cast : ℤ → ℝ) := by
  ext r c
  rw [G_apply, map_apply, Matrix.mul_apply]
  simp [B, aS, Matrix.mul_diagonal, Fin.sum_univ_four]
  ring

lemma G_S₁ : G aS (T (-1) * V₁) = ((12 : ℤ) • S₁).map (Int.cast : ℤ → ℝ) := by
  rw [G_eq_map]; congr 1; decide +kernel

lemma G_S₂ : G aS (T 1 * V₂) = ((12 : ℤ) • S₂).map (Int.cast : ℤ → ℝ) := by
  rw [G_eq_map]; congr 1; decide +kernel

/-- The forms of Schiemann are not equivalent over `ℤ`. -/
theorem S_not_equivalent :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧ Uᵀ * S₁ * U = S₂ := by
  rintro ⟨U, hU, h⟩
  have h1 : G aS (T (-1) * V₁ * U) = G aS (T 1 * V₂) := by
    rw [G_eq_map, transpose_mul]
    have e : (T (-1) * V₁)ᵀ * diagonal ![1, 7, 13, 19] * (T (-1) * V₁) = (12 : ℤ) • S₁ := by
      decide +kernel
    rw [G_S₂, ← h]
    congr 1
    calc Uᵀ * (T (-1) * V₁)ᵀ * diagonal ![1, 7, 13, 19] * (T (-1) * V₁ * U)
        = Uᵀ * ((T (-1) * V₁)ᵀ * diagonal ![1, 7, 13, 19] * (T (-1) * V₁)) * U := by
          simp only [Matrix.mul_assoc]
      _ = (12 : ℤ) • (Uᵀ * S₁ * U) := by rw [e, Matrix.mul_smul, Matrix.smul_mul]
  have hW : IsUnit (V₁ * U).det := by rw [det_mul]; exact V₁_det.mul hU
  have h2 : G aS (T 1 * (V₂ * (V₁ * U)⁻¹)) = G aS (T (-1)) := by
    rw [← Matrix.mul_assoc, ← congr_G, ← h1, congr_G, Matrix.mul_assoc (T (-1)),
      Matrix.mul_assoc (T (-1)), Matrix.mul_nonsing_inv _ hW, Matrix.mul_one]
  have hdet : IsUnit (V₂ * (V₁ * U)⁻¹).det := by
    rw [det_mul]; exact V₂_det.mul ((V₁ * U).isUnit_nonsing_inv_det hW)
  obtain ⟨t, ht⟩ := separa_of_injective aS_pos aS_injective
  exact ht (S_eq_of_gram aS_pos hdet h2 t)

/-- Multiplication by an invertible matrix, as a bijection. -/
noncomputable def VEquiv {V : Matrix (Fin 4) (Fin 4) ℤ} (h : IsUnit V.det) :
    (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) where
  toFun x := V *ᵥ x
  invFun x := V⁻¹ *ᵥ x
  left_inv x := by simp [mulVec_mulVec, Matrix.nonsing_inv_mul _ h]
  right_inv x := by simp [mulVec_mulVec, Matrix.mul_nonsing_inv _ h]

/-- The two forms of Schiemann represent every integer the same number of times. -/
theorem S_same_representations :
    ∃ e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ), ∀ x, e x ⬝ᵥ S₂ *ᵥ e x = x ⬝ᵥ S₁ *ᵥ x := by
  obtain ⟨e, he⟩ := exists_equiv_abs_int
  have q1 : ∀ x : Fin 4 → ℤ, ∑ i, (![1, 7, 13, 19] : Fin 4 → ℤ) i * (T (-1) *ᵥ (V₁ *ᵥ x)) i ^ 2 =
      12 * (x ⬝ᵥ S₁ *ᵥ x) := by
    intro x
    simp only [T_mulVec]
    simp [V₁, S₁, mulVec, dotProduct, Fin.sum_univ_four]; ring
  have q2 : ∀ x : Fin 4 → ℤ, ∑ i, (![1, 7, 13, 19] : Fin 4 → ℤ) i * (T 1 *ᵥ (V₂ *ᵥ x)) i ^ 2 =
      12 * (x ⬝ᵥ S₂ *ᵥ x) := by
    intro x
    simp only [T_mulVec]
    simp [V₂, S₂, mulVec, dotProduct, Fin.sum_univ_four]; ring
  refine ⟨(VEquiv V₁_det).trans (e.symm.trans (VEquiv V₂_det).symm), fun x => ?_⟩
  set y := ((VEquiv V₁_det).trans (e.symm.trans (VEquiv V₂_det).symm)) x with hy
  have h1 : e (V₂ *ᵥ y) = V₁ *ᵥ x := by
    change e (VEquiv V₂_det y) = VEquiv V₁_det x
    simp [hy]
  have h2 := q1 x
  have h3 := q2 y
  have h4 : ∀ i, (T (-1) *ᵥ (V₁ *ᵥ x)) i ^ 2 = (T 1 *ᵥ (V₂ *ᵥ y)) i ^ 2 := fun i => by
    rw [← h1]; exact sq_eq_sq_iff_abs_eq_abs _ _ |>.2 (he _ i)
  simp only [h4] at h2
  linarith

end ConwaySloane
