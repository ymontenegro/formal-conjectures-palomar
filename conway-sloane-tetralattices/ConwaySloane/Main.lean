/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Converse
public import ConwaySloane.FlatTori

/-!
# The main theorems

`L 1 a` and `L (-1) a` are the lattices `L₊` and `L₋` of `ℝ⁴` spanned by the columns of
`diag(√a₀, √a₁, √a₂, √a₃) · T± / √12`, for real `a₀, a₁, a₂, a₃ > 0`.
-/

@[expose] public section

open Matrix

namespace ConwaySloane

variable {a : Fin 4 → ℝ}

/-! ### Equal lengths -/

/-- The bijection `Ψ` of Conway and Sloane, in integer coordinates. -/
def ΨEquiv : {v // Mem 1 v} ≃ {v // Mem (-1) v} where
  toFun v := ⟨Ψ v, v.2.Ψ (Or.inl rfl)⟩
  invFun v := ⟨Ψ v, by simpa using v.2.Ψ (Or.inr rfl)⟩
  left_inv v := Subtype.ext (Ψ_Ψ _)
  right_inv v := Subtype.ext (Ψ_Ψ _)

/-- Integer coordinates of the points of the lattice. -/
noncomputable def coord {s : ℤ} (hs : s = 1 ∨ s = -1) (ha : ∀ i, 0 < a i) :
    {v // Mem s v} ≃ L s a :=
  Equiv.ofBijective (fun v => ⟨emb a v, (mem_L hs a _).2 ⟨v, v.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (emb_injective ha (congrArg Subtype.val h)), fun ⟨x, hx⟩ => by
      obtain ⟨v, hv, rfl⟩ := (mem_L hs a x).1 hx
      exact ⟨⟨v, hv⟩, rfl⟩⟩

/-- A bijection `L₊ → L₋` that preserves the absolute value of every coordinate. -/
theorem exists_equiv_abs_coord (ha : ∀ i, 0 < a i) :
    ∃ e : L 1 a ≃ L (-1) a, ∀ x i, |(e x : E) i| = |(x : E) i| := by
  refine ⟨(coord (Or.inl rfl) ha).symm.trans (ΨEquiv.trans (coord (Or.inr rfl) ha)), fun x i => ?_⟩
  obtain ⟨v, rfl⟩ := (coord (Or.inl rfl) ha).surjective x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change |√(a i) * (Ψ v i : ℤ) / √12| = |√(a i) * ((v : Fin 4 → ℤ) i : ℤ) / √12|
  rw [abs_div, abs_mul, ← Int.cast_abs, abs_Ψ, Int.cast_abs, ← abs_mul, ← abs_div]

lemma norm_eq_of_abs {x y : E} (h : ∀ i, |x i| = |y i|) : ‖x‖ = ‖y‖ := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, h]

/-- The bijection preserves lengths. -/
theorem exists_equiv_norm (ha : ∀ i, 0 < a i) :
    ∃ e : L 1 a ≃ L (-1) a, ∀ x, ‖(e x : E)‖ = ‖(x : E)‖ := by
  obtain ⟨e, he⟩ := exists_equiv_abs_coord ha
  exact ⟨e, fun x => norm_eq_of_abs (he x)⟩

lemma finite_norm_eq {s : ℤ} (hs : s = 1 ∨ s = -1) (ha : ∀ i, 0 < a i) (r : ℝ) :
    {x : E | x ∈ L s a ∧ ‖x‖ = r}.Finite := by
  refine ((finite_ball ha (12 * r ^ 2)).image (emb a)).subset ?_
  rintro x ⟨hx, rfl⟩
  obtain ⟨v, -, rfl⟩ := (mem_L hs a x).1 hx
  refine ⟨v, ?_, rfl⟩
  refine le_of_eq (?_ : B a v v = _)
  rw [← real_inner_self_eq_norm_sq, inner_emb ha]; ring

/-- For every `r`, both lattices have the same finite number of vectors of norm `r`. -/
theorem ncard_norm_eq (ha : ∀ i, 0 < a i) (r : ℝ) :
    {x : E | x ∈ L 1 a ∧ ‖x‖ = r}.ncard = {x : E | x ∈ L (-1) a ∧ ‖x‖ = r}.ncard := by
  obtain ⟨e, he⟩ := exists_equiv_norm ha
  refine Set.ncard_congr (fun x hx => (e ⟨x, hx.1⟩ : E)) (fun x hx => ⟨(e _).2, ?_⟩) ?_ ?_
  · rw [he]; exact hx.2
  · intro x y hx hy h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · rintro y ⟨hy, hr⟩
    refine ⟨e.symm ⟨y, hy⟩, ⟨(e.symm _).2, ?_⟩, by simp⟩
    rw [← he, e.apply_symm_apply]; exact hr

/-! ### Isometries -/

/-- A linear isometry of `ℝ⁴` maps `L₊` onto `L₋` if and only if two parameters coincide. -/
theorem isometric_iff (ha : ∀ i, 0 < a i) :
    (∃ g : E ≃ₗᵢ[ℝ] E, g '' (L 1 a : Set E) = L (-1) a) ↔ ¬ Function.Injective a := by
  constructor
  · rintro ⟨g, hg⟩ hinj
    obtain ⟨t, ht⟩ := separa_of_injective ha hinj
    exact ht (S_eq_of_isometry ha g hg t)
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, h, hij⟩ := h
    exact exists_isometry_of_eq hij h

/-- `L₊` and `L₋` are isometric as metric spaces if and only if two parameters coincide. An
isometry is not assumed to be linear, or to extend to `ℝ⁴`. -/
theorem intrinsic_isometric_iff (ha : ∀ i, 0 < a i) :
    Nonempty (L 1 a ≃ᵢ L (-1) a) ↔ ¬ Function.Injective a := by
  constructor
  · rintro ⟨f⟩ hinj
    obtain ⟨t, ht⟩ := separa_of_injective ha hinj
    apply ht
    let F : L 1 a → L (-1) a := fun x => f x - f 0
    have hd : ∀ x y, ‖(F x : E) - F y‖ = ‖(x : E) - y‖ := fun x y => by
      have := f.dist_eq x y
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at this
      rw [← this]; congr 1; simp [F]
    have hn : ∀ x, ‖(F x : E)‖ = ‖(x : E)‖ := fun x => by simpa [F] using hd x 0
    have hi : ∀ x y, inner ℝ (F x : E) (F y) = inner ℝ (x : E) y := fun x y => by
      rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
        real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, hd, hn, hn]
    refine S_eq_of_rel ha (fun v w => ∃ x : L 1 a, (x : E) = emb a v ∧ (F x : E) = emb a w)
      ?_ ?_ ?_ t
    · intro v hv
      let x : L 1 a := ⟨emb a v, (mem_L (Or.inl rfl) a _).2 ⟨v, hv, rfl⟩⟩
      obtain ⟨w, hw, h⟩ := (mem_L (Or.inr rfl) a _).1 (F x).2
      exact ⟨w, hw, x, rfl, h.symm⟩
    · intro w hw
      let y : L (-1) a := ⟨emb a w, (mem_L (Or.inr rfl) a _).2 ⟨w, hw, rfl⟩⟩
      obtain ⟨v, hv, h⟩ := (mem_L (Or.inl rfl) a _).1 (f.symm (y + f 0)).2
      exact ⟨v, hv, _, h.symm, by simp [F, y]⟩
    · rintro v v' w w' ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
      have := hi x y
      rw [hx, hx', hy, hy', inner_emb ha, inner_emb ha] at this
      linarith
  · intro h
    obtain ⟨g, hg⟩ := (isometric_iff ha).2 h
    have h1 : ∀ x : L 1 a, g x ∈ L (-1) a := fun x => by
      rw [← SetLike.mem_coe, ← hg]; exact ⟨x, x.2, rfl⟩
    refine ⟨⟨Equiv.ofBijective (fun x => ⟨g x, h1 x⟩) ⟨fun x y e => ?_, fun y => ?_⟩, ?_⟩⟩
    · exact Subtype.ext (g.injective (congrArg Subtype.val e))
    · have hy : (y : E) ∈ g '' (L 1 a : Set E) := by rw [hg]; exact y.2
      obtain ⟨x, hx, e⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    · exact Isometry.of_dist_eq fun x y => g.dist_map x y

/-- `L s a` is a full lattice of `ℝ⁴` for `s = ±1`. -/
theorem exists_isZLattice {s : ℤ} (hs : s = 1 ∨ s = -1) (ha : ∀ i, 0 < a i) :
    ∃ _ : DiscreteTopology (L s a), IsZLattice ℝ (L s a) :=
  have := discrete_L hs ha
  ⟨this, isZLattice_L hs ha⟩

/-- The main theorem, in the form of `Challenge.lean`. -/
theorem conway_sloane_main (ha : ∀ i, 0 < a i) :
    (∃ e : L 1 a ≃ L (-1) a, ∀ x, ‖(e x : E)‖ = ‖(x : E)‖) ∧
    (∀ r : ℝ, {x : E | x ∈ L 1 a ∧ ‖x‖ = r}.Finite ∧ {x : E | x ∈ L (-1) a ∧ ‖x‖ = r}.Finite ∧
      {x : E | x ∈ L 1 a ∧ ‖x‖ = r}.ncard = {x : E | x ∈ L (-1) a ∧ ‖x‖ = r}.ncard) ∧
    (Nonempty (L 1 a ≃ᵢ L (-1) a) ↔ ¬ Function.Injective a) ∧
    ((∃ g : E ≃ₗᵢ[ℝ] E, g '' (L 1 a : Set E) = L (-1) a) ↔ ¬ Function.Injective a) :=
  ⟨exists_equiv_norm ha, fun r => ⟨finite_norm_eq (Or.inl rfl) ha r,
    finite_norm_eq (Or.inr rfl) ha r, ncard_norm_eq ha r⟩, intrinsic_isometric_iff ha,
    isometric_iff ha⟩

/-! ### Gram matrices -/

/-- The integral version: the Gram matrices are equivalent over `ℤ` if and only if two parameters
coincide. -/
theorem gram_equiv_iff (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) :
    (¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧
      (U.map (Int.cast : ℤ → ℝ))ᵀ * gram 1 a * U.map (Int.cast : ℤ → ℝ) = gram (-1) a) ↔
    Function.Injective a := by
  have hg : ∀ s, gram s a = G a (T s) := fun _ => rfl
  simp only [hg, congr_G]
  rw [not_iff_comm]
  constructor
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, h, hij⟩ := h
    exact exists_gram_of_eq hij h
  · rintro ⟨U, hU, h⟩ hinj
    obtain ⟨t, ht⟩ := separa_of_injective ha hinj
    exact ht (S_eq_of_gram ha hU h t)

/-! ### Flat tori -/

/-- The flat tori `ℝ⁴/L₊` and `ℝ⁴/L₋`, with the quotient distance, are isometric as metric spaces
if and only if two parameters coincide. -/
theorem isometric_tori_iff (ha : ∀ i, 0 < a i) :
    Nonempty ((E ⧸ L 1 a) ≃ᵢ (E ⧸ L (-1) a)) ↔ ¬ Function.Injective a := by
  have := discrete_L (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) ha
  have := discrete_L (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1) ha
  rw [torus_isometric_iff, isometric_iff ha]

end ConwaySloane
