/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Permutations
public import ConwaySloane.Geometry

/-!
# Isometries: the obstruction, and the construction when two parameters coincide
-/

@[expose] public section

open Matrix

namespace ConwaySloane

lemma eq_of_B {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) {v w : Fin 4 → ℤ} (h1 : B a v v = B a v w)
    (h2 : B a w w = B a v w) : v = w := by
  have h : ∑ i, a i * ((v i : ℝ) - w i) ^ 2 = 0 := by
    have e : ∑ i, a i * ((v i : ℝ) - w i) ^ 2 = B a v v - 2 * B a v w + B a w w := by
      simp only [B, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1, h2]; ring
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (ha i).le (sq_nonneg _))).1 h i (Finset.mem_univ i)
  have := (mul_eq_zero.1 hi).resolve_left (ha i).ne'
  exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- A correspondence preserving the inner product equalizes the invariants. -/
theorem S_eq_of_rel {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) {s s' : ℤ}
    (R : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Prop)
    (h1 : ∀ v, Mem s v → ∃ w, Mem s' w ∧ R v w) (h2 : ∀ w, Mem s' w → ∃ v, Mem s v ∧ R v w)
    (h3 : ∀ v v' w w', R v w → R v' w' → B a w w' = B a v v') (t : ℝ) : S s a t = S s' a t := by
  classical
  have h1' : ∀ v, ∃ w, Mem s v → Mem s' w ∧ R v w := fun v => by
    by_cases h : Mem s v
    · obtain ⟨w, hw⟩ := h1 v h; exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose e he using h1'
  refine S_eq_of_bijOn e ⟨fun v hv => (he v hv).1, fun v hv w hw h => ?_, fun w hw => ?_⟩
    (fun v w hv hw => h3 _ _ _ _ (he v hv).2 (he w hw).2) t
  · have rv := (he v hv).2
    have rw' := (he w hw).2
    rw [← h] at rw'
    exact eq_of_B ha ((h3 _ _ _ _ rv rv).symm.trans (h3 _ _ _ _ rv rw'))
      ((h3 _ _ _ _ rw' rw').symm.trans (h3 _ _ _ _ rv rw'))
  · obtain ⟨v, hv, hR⟩ := h2 w hw
    have rv := (he v hv).2
    exact ⟨v, hv, eq_of_B ha ((h3 _ _ _ _ rv rv).trans (h3 _ _ _ _ rv hR).symm)
      ((h3 _ _ _ _ hR hR).trans (h3 _ _ _ _ rv hR).symm)⟩

/-- A linear isometry between the lattices equalizes the invariants. -/
theorem S_eq_of_isometry {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (g : E ≃ₗᵢ[ℝ] E)
    (hg : g '' (L 1 a : Set E) = L (-1) a) (t : ℝ) : S 1 a t = S (-1) a t := by
  refine S_eq_of_rel ha (fun v w => g (emb a v) = emb a w) ?_ ?_ ?_ t
  · intro v hv
    have : g (emb a v) ∈ (L (-1) a : Set E) :=
      hg ▸ ⟨_, (mem_L (Or.inl rfl) a _).2 ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨w, hw, h⟩ := (mem_L (Or.inr rfl) a _).1 this
    exact ⟨w, hw, h.symm⟩
  · intro w hw
    have : emb a w ∈ g '' (L 1 a : Set E) :=
      hg ▸ (mem_L (Or.inr rfl) a _).2 ⟨w, hw, rfl⟩
    obtain ⟨x, hx, h⟩ := this
    obtain ⟨v, hv, rfl⟩ := (mem_L (Or.inl rfl) a _).1 hx
    exact ⟨v, hv, h⟩
  · intro v v' w w' h h'
    have := g.inner_map_map (emb a v) (emb a v')
    rw [h, h', inner_emb ha, inner_emb ha] at this
    linarith

/-- Signed transposition, as an isometry of `ℝ⁴`. -/
noncomputable def PE {i j : Fin 4} (hij : i ≠ j) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := LinearEquiv.ofInvolutive
    { toFun := fun x => WithLp.toLp 2 fun k => (sgn i j k : ℝ) * x (Equiv.swap i j k)
      map_add' := fun x y => by ext k; simp [mul_add]
      map_smul' := fun c x => by ext k; simp; ring }
    (fun x => by
      ext k
      have h : (sgn i j k : ℝ) * sgn i j (Equiv.swap i j k) = 1 := by
        exact_mod_cast sgn_swap i j k hij
      simp [← mul_assoc, h])
  norm_map' := fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap i j) fun k => ‖x k‖ ^ 2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : (sgn i j k : ℝ) * sgn i j k = 1 := by exact_mod_cast sgn_mul_self i j k
    simp only [Real.norm_eq_abs, sq_abs]
    change ((sgn i j k : ℝ) * x (Equiv.swap i j k)) ^ 2 = _
    linear_combination (x (Equiv.swap i j k)) ^ 2 * h

lemma PE_emb {a : Fin 4 → ℝ} {i j : Fin 4} (hij : i ≠ j) (h : a i = a j) (v : Fin 4 → ℤ) :
    PE hij (emb a v) = emb a (P i j v) := by
  ext k
  have hk : a (Equiv.swap i j k) = a k := by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2 <;> simp [*]
  change (sgn i j k : ℝ) * (√(a (Equiv.swap i j k)) * v (Equiv.swap i j k) / √12) =
    √(a k) * ((sgn i j k * v (Equiv.swap i j k) : ℤ) : ℝ) / √12
  rw [hk]; push_cast; ring

/-- If two parameters coincide, an isometry of `ℝ⁴` maps `L₊` onto `L₋`. -/
theorem exists_isometry_of_eq {a : Fin 4 → ℝ} {i j : Fin 4} (hij : i ≠ j) (h : a i = a j) :
    ∃ g : E ≃ₗᵢ[ℝ] E, g '' (L 1 a : Set E) = L (-1) a := by
  refine ⟨PE hij, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (mem_L (Or.inl rfl) a _).1 hx
    exact (mem_L (Or.inr rfl) a _).2 ⟨_, Mem.P (Or.inl rfl) hij hv, (PE_emb hij h v).symm⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := (mem_L (Or.inr rfl) a _).1 hx
    have hw' : Mem 1 (P i j w) := by simpa using Mem.P (Or.inr rfl) hij hw
    exact ⟨_, (mem_L (Or.inl rfl) a _).2 ⟨_, hw', rfl⟩, by rw [PE_emb hij h, P_P hij]⟩

/-! ### Gram matrices -/

/-- `Mᵀ · diag(a) · M`. -/
def G (a : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (M.map (Int.cast : ℤ → ℝ))ᵀ * diagonal a * M.map (Int.cast : ℤ → ℝ)

lemma G_apply (a : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℤ) (r c : Fin 4) :
    G a M r c = B a (fun k => M k r) (fun k => M k c) := by
  rw [G, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, map_apply, B]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma congr_G (a : Fin 4 → ℝ) (M U : Matrix (Fin 4) (Fin 4) ℤ) :
    (U.map (Int.cast : ℤ → ℝ))ᵀ * G a M * U.map (Int.cast : ℤ → ℝ) = G a (M * U) := by
  have : (M * U).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [G, G, this, transpose_mul]
  simp only [Matrix.mul_assoc]

lemma B_mulVec (a : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℤ) (x y : Fin 4 → ℤ) :
    B a (M *ᵥ x) (M *ᵥ y) = ∑ r, ∑ c, (x r : ℝ) * G a M r c * y c := by
  simp only [G_apply, B, mulVec, dotProduct, Fin.sum_univ_four]
  push_cast
  ring

/-- An integral equivalence of the Gram matrices equalizes the invariants. -/
theorem S_eq_of_gram {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) {U : Matrix (Fin 4) (Fin 4) ℤ}
    (hU : IsUnit U.det) (h : G a (T 1 * U) = G a (T (-1))) (t : ℝ) : S 1 a t = S (-1) a t := by
  refine S_eq_of_rel ha (fun v w => ∃ y, w = T (-1) *ᵥ y ∧ v = T 1 *ᵥ (U *ᵥ y)) ?_ ?_ ?_ t
  · intro v hv
    obtain ⟨x, rfl⟩ := (mem_iff (Or.inl rfl) v).1 hv
    refine ⟨_, (mem_iff (Or.inr rfl) _).2 ⟨U⁻¹ *ᵥ x, rfl⟩, _, rfl, ?_⟩
    rw [mulVec_mulVec x U, Matrix.mul_nonsing_inv _ hU, one_mulVec]
  · intro w hw
    obtain ⟨y, rfl⟩ := (mem_iff (Or.inr rfl) w).1 hw
    exact ⟨_, (mem_iff (Or.inl rfl) _).2 ⟨_, rfl⟩, y, rfl, rfl⟩
  · rintro _ _ _ _ ⟨y, rfl, rfl⟩ ⟨y', rfl, rfl⟩
    rw [mulVec_mulVec, mulVec_mulVec, B_mulVec, B_mulVec, h]

/-- Matrix of the signed transposition. -/
def PM (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  .of fun k l => if l = Equiv.swap i j k then sgn i j k else 0

/-- Integral change of basis realizing the transposition `(i j)`. -/
def UM (s : ℤ) (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  ((T s)ᵀ * (PM i j * T (-s))).map (· / 12)

lemma T_mul_UM : ∀ i j, i ≠ j → T 1 * UM 1 i j = PM i j * T (-1) := by decide +kernel

lemma UM_mul_UM : ∀ i j, i ≠ j → UM 1 i j * UM (-1) i j = 1 := by decide +kernel

lemma PM_mul (i j : Fin 4) (M : Matrix (Fin 4) (Fin 4) ℤ) (c : Fin 4) :
    (fun k => (PM i j * M) k c) = P i j fun k => M k c := by
  ext k; simp [PM, Matrix.mul_apply, P]

/-- If two parameters coincide, the Gram matrices are equivalent over `ℤ`. -/
theorem exists_gram_of_eq {a : Fin 4 → ℝ} {i j : Fin 4} (hij : i ≠ j) (h : a i = a j) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧ G a (T 1 * U) = G a (T (-1)) := by
  refine ⟨UM 1 i j, Matrix.isUnit_det_of_right_inverse (UM_mul_UM i j hij), ?_⟩
  have hs : a ∘ Equiv.swap i j = a := by
    ext k
    rw [Function.comp, Equiv.swap_apply_def]; split_ifs with h1 h2 <;> simp [*]
  ext r c
  rw [T_mul_UM i j hij, G_apply, G_apply, PM_mul, PM_mul]
  conv_lhs => rw [← hs]
  exact B_P a i j _ _

end ConwaySloane
