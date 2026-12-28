/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.InductionStep

/-!
# From the tame subgroup to the class `𝒜`

Each generator is an elementary change followed by the scaling of one coordinate.
-/

@[expose] public noncomputable section

open MvPolynomial Nagata
namespace NagataWild
namespace Induct
variable {k : Type*} [Field k]

/-- `𝒜` is stable under `F i ↦ a F i + q` with `a ≠ 0` and `q ∈ others F i`. -/
lemma ClassA.elementary (I : Inputs k) {F : Fin 3 → P k} (h : ClassA F) (i : Fin 3) {a : k}
    (ha : a ≠ 0)
    {q : P k} (hq : q ∈ others F i) : ClassA (Function.update F i (C a * F i + q)) := by
  have h1 := stable_of_classA I F h i (C a⁻¹ * q) (mul_mem (C_mem _ _) hq)
  have h2 := h1.scale (c := Function.update 1 i a) (by
    intro j; by_cases hj : j = i
    · subst hj; simpa using ha
    · simp [hj])
  convert h2 using 1
  funext j
  by_cases hj : j = i
  · subst hj
    have : (C a * C a⁻¹ : P k) = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    simp only [Induct.scale, Function.update_self, move_same]
    linear_combination -q * this
  · simp [Induct.scale, move, hj]

lemma map_mem_others (g : P k ≃ₐ[k] P k) {i : Fin 3} {q : P k}
    (hq : q ∈ supported k ({i}ᶜ : Set (Fin 3))) : g q ∈ others (coords g) i := by
  have h : (supported k ({i}ᶜ : Set (Fin 3))).map (g : P k →ₐ[k] P k) = others (coords g) i := by
    rw [supported, AlgHom.map_adjoin, ← Set.image_comp]; rfl
  rw [← h]; exact ⟨q, hq, rfl⟩

/-- Composition with an elementary automorphism, in terms of triples. -/
lemma ClassA.mul_elementary (I : Inputs k) {g e : P k ≃ₐ[k] P k} (h : ClassA (coords g))
    (he : IsElementary k e) : ClassA (coords (g * e)) := by
  obtain ⟨i, a, ha, q, hq, hi, hj⟩ := he
  convert h.elementary I i ha (map_mem_others g hq) using 1
  funext j
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    change g (e (X j)) = _
    rw [hi, map_add, map_mul, show g (C a) = C a from g.commutes a]; rfl
  · rw [Function.update_of_ne hji]
    change g (e (X j)) = g (X j)
    rw [hj j hji]

/-- The inverse of an elementary automorphism is elementary. -/
lemma elementary_inv {e : P k ≃ₐ[k] P k} (he : IsElementary k e) : IsElementary k e⁻¹ := by
  obtain ⟨i, a, ha, q, hq, hi, hj⟩ := he
  have hX : ∀ j, j ≠ i → e⁻¹ (X j) = X j := fun j hji =>
    (AlgEquiv.symm_apply_eq e).mpr (hj j hji).symm
  have hfix : e⁻¹ q = q := by
    rw [supported_eq_range_rename] at hq
    obtain ⟨r, rfl⟩ := hq
    change e⁻¹ (rename _ r) = rename _ r
    have : ((e⁻¹ : P k ≃ₐ[k] P k) : P k →ₐ[k] P k).comp
        (rename ((↑) : ({i}ᶜ : Set (Fin 3)) → Fin 3)) = rename (↑) := by
      apply MvPolynomial.algHom_ext
      intro j; simpa using hX j j.2
    exact DFunLike.congr_fun this r
  have haa : (C a⁻¹ * C a : P k) = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  refine ⟨i, a⁻¹, inv_ne_zero ha, -(C a⁻¹ * q),
    neg_mem (mul_mem (C_mem _ _) hq), ?_, hX⟩
  have h1 : e⁻¹ (e (X i)) = X i := e.symm_apply_apply _
  rw [hi, map_add, map_mul, hfix, show e⁻¹ (C a) = C a from (e⁻¹).commutes a] at h1
  linear_combination C a⁻¹ * h1 - e⁻¹ (X i) * haa

lemma terna_one : coords (1 : P k ≃ₐ[k] P k) = X := rfl

lemma classA_one : ClassA (coords (1 : P k ≃ₐ[k] P k)) := by
  rw [terna_one]
  refine .base ?_ ?_
  · have : triple (X 0) (X 1) (X 2 : P k) = X 0 * X 1 * X 2 := by
      simp [triple, bracket, euler, pderiv_X]; ring
    rw [Indep3, this]
    exact mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)
  · simp [grT, gr_X, weight, weightSum]

/-- The coordinates of a tame automorphism lie in `𝒜`. -/
theorem classA_of_mem_tame (I : Inputs k) {e : P k ≃ₐ[k] P k} (he : e ∈ tame k) : ClassA
    (coords e) := by
  induction he using Subgroup.closure_induction_right with
  | one => exact classA_one
  | mul_right x _ y hy ih => exact ih.mul_elementary I hy
  | mul_inv_cancel x _ y hy ih => exact ih.mul_elementary I (elementary_inv hy)

/-- The reduction criterion with quasi Shestakov–Umirbaev reductions, from the results of §§3–5. -/
theorem reducible_of (I : Inputs k) {e : P k ≃ₐ[k] P k} (he : e ∈ tame k)
    (h : weightSum < grT (coords e)) : AdmitsElem (coords e) ∨ AdmitsQSU (coords e) := by
  rcases (classA_of_mem_tame I he).inv h with ⟨i, q, hq, hlt, _⟩ | ⟨σ, G, hQ, _⟩
  · exact .inl ⟨i, move (coords e) i q, q, hq, rfl, by simpa using hlt⟩
  · exact .inr ⟨σ, G, hQ⟩

end Induct
end NagataWild
