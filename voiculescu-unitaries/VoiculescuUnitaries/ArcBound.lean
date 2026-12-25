/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Triangle
public import VoiculescuUnitaries.Winding

/-!
# The arc bound for the Weyl relation

Let `S` and `Ω` be unitaries with `ΩS = ωSΩ`, where `ω = e^{2πi/n}`, and let `U` and `V` be
commuting unitaries. For `X = SU*`, `Y = ΩV*`, `X' = VXV*` and `Y' = UYU*` one has
`Y X' = ω X Y'`. If the arcs of `X` and `Y` add up to less than `π - π/n`, two homotopies give
different winding numbers to the same loop. Arcs are measured by angles between vectors, without
eigenvalues or matrix logarithms.
-/

@[expose] public section

open Matrix InnerProductGeometry
open scoped Matrix.Norms.L2Operator unitInterval

namespace VoiculescuUnitaries

/-! ### Angles between vectors -/

section Angles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point of the segment from `x` to `z` is nonzero, and its angle with `x` is at most the angle
between `x` and `z`, if this angle is less than `π`. -/
theorem angle_lerp_le {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) (h : angle x z < Real.pi) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (1 - s) • x + s • z ≠ 0 ∧ angle x ((1 - s) • x + s • z) ≤ angle x z := by
  have h0 : (1 - s) • x + s • z ≠ 0 := by
    intro h0
    rcases hs.eq_or_lt with rfl | hs
    · simp [hx] at h0
    rcases hs'.eq_or_lt with rfl | hs'
    · simp [hz] at h0
    refine h.ne (angle_eq_pi_iff.2 ⟨hx, -((1 - s) / s), ?_, ?_⟩)
    · have : 0 < (1 - s) / s := div_pos (by linarith) hs
      linarith
    · have e : s • z = -((1 - s) • x) := by rw [eq_neg_iff_add_eq_zero, add_comm, h0]
      calc z = s⁻¹ • (s • z) := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        _ = -((1 - s) / s) • x := by rw [e, smul_neg, smul_smul, neg_smul]; congr 2; ring
  refine ⟨h0, ?_⟩
  have hm : (1 - s) • x + s • z ∈ Submodule.span NNReal {x, z} :=
    Submodule.mem_span_pair.2 ⟨⟨1 - s, by linarith⟩, ⟨s, hs⟩, rfl⟩
  rw [angle_eq_angle_add_add_angle_add_of_mem_span h0 hm]
  linarith [angle_nonneg ((1 - s) • x + s • z) z]

/-- Chord and angle for two vectors of the same norm. -/
theorem angle_le_two_arcsin {x z : E} (hx : x ≠ 0) (hxz : ‖z‖ = ‖x‖) {a : ℝ}
    (h : ‖z - x‖ ≤ a * ‖x‖) : angle x z ≤ 2 * Real.arcsin (a / 2) := by
  have hp : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h0 := angle_nonneg x z
  have hπ := angle_le_pi x z
  have hs : 0 ≤ Real.sin (angle x z / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : ‖z - x‖ * ‖z - x‖ =
      (2 * Real.sin (angle x z / 2) * ‖x‖) * (2 * Real.sin (angle x z / 2) * ‖x‖) := by
    have l := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x z
    have c : Real.cos (angle x z) = 1 - 2 * Real.sin (angle x z / 2) ^ 2 := by
      have := Real.cos_two_mul (angle x z / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (angle x z / 2)]
    rw [norm_sub_rev, l, hxz, c]; ring
  have e' := (mul_self_inj (norm_nonneg _) (by positivity)).1 e
  have hle : Real.sin (angle x z / 2) ≤ a / 2 := by
    rw [e'] at h
    have := le_of_mul_le_mul_right h hp
    linarith
  have := Real.monotone_arcsin hle
  rw [Real.arcsin_sin (by linarith) (by linarith)] at this
  linarith

end Angles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The action of a matrix on Euclidean space. -/
noncomputable abbrev act (A : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  toEuclideanCLM (n := ι) (𝕜 := ℂ) A

/-- `A` kills no nonzero vector and turns each vector by an angle of at most `α`. -/
def Arc (A : Matrix ι ι ℂ) (α : ℝ) : Prop := ∀ v ≠ 0, act A v ≠ 0 ∧ angle v (act A v) ≤ α

theorem Arc.det_ne_zero {A : Matrix ι ι ℂ} {α : ℝ} (h : Arc A α) : A.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hA⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine (h (WithLp.toLp 2 v) fun e ↦ hv (by simpa using e)).1 ?_
  rw [act, toEuclideanCLM_toLp, hA]; rfl

theorem Arc.mul {A B : Matrix ι ι ℂ} {α β : ℝ} (hA : Arc A α) (hB : Arc B β) :
    Arc (A * B) (α + β) := by
  intro v hv
  obtain ⟨h1, h2⟩ := hB v hv
  obtain ⟨h3, h4⟩ := hA _ h1
  have e : act (A * B) v = act A (act B v) := by simp [act]
  rw [e]
  exact ⟨h3, (angle_le_angle_add_angle _ _ _).trans (by linarith)⟩

/-- The segment from the identity to `A`. -/
noncomputable def lp (s : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1 - s : ℝ) : ℂ) • 1 + (s : ℂ) • A

theorem act_lp (s : ℝ) (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (lp s A) v = (1 - s) • v + s • act A v := by
  simp [act, lp, ← Complex.coe_smul]

theorem Arc.lp {A : Matrix ι ι ℂ} {α : ℝ} (h : Arc A α) (hα : α < Real.pi) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) : Arc (lp s A) α := by
  intro v hv
  obtain ⟨h1, h2⟩ := h v hv
  obtain ⟨h3, h4⟩ := angle_lerp_le hv h1 (h2.trans_lt hα) hs hs'
  rw [act_lp]
  exact ⟨h3, h4.trans h2⟩

/-- The arc of a unitary matrix in terms of its distance to the identity. -/
theorem arc_of_mem_unitary {A : Matrix ι ι ℂ} (hA : A ∈ unitaryGroup ι ℂ) :
    Arc A (2 * Real.arcsin (‖A - 1‖ / 2)) := by
  intro v hv
  have hn : ∀ B ∈ unitaryGroup ι ℂ, ∀ w, ‖act B w‖ ≤ ‖w‖ := fun B hB w ↦ by
    have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hv (Subsingleton.elim _ _)
    have := (act B).le_opNorm w
    rwa [l2_opNorm_toEuclideanCLM, CStarRing.norm_of_mem_unitary hB, one_mul] at this
  have e : ‖act A v‖ = ‖v‖ := by
    refine le_antisymm (hn A hA v) ?_
    have := hn _ (Unitary.star_mem hA) (act A v)
    have e : act (star A) (act A v) = act (star A * A) v := by simp [act]
    rw [e, mem_unitaryGroup_iff'.1 hA] at this
    simpa [act] using this
  refine ⟨norm_pos_iff.1 (e ▸ norm_pos_iff.2 hv), angle_le_two_arcsin hv e ?_⟩
  have := (act (A - 1)).le_opNorm v
  rw [l2_opNorm_toEuclideanCLM, act, map_sub, map_one] at this
  exact this

/-- Multiplication by `e^{iθ}` turns vectors by at most `|θ|`. -/
theorem arc_smul_one (θ : ℝ) :
    Arc (Complex.exp (θ * Complex.I) • (1 : Matrix ι ι ℂ)) |θ| := by
  intro v hv
  have e : act (Complex.exp (θ * Complex.I) • (1 : Matrix ι ι ℂ)) v =
      Complex.exp (θ * Complex.I) • v := by simp [act]
  have hn : ‖Complex.exp (θ * Complex.I) • v‖ = ‖v‖ := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [e]
  refine ⟨smul_ne_zero (Complex.exp_ne_zero _) hv, ?_⟩
  rcases le_total |θ| Real.pi with h | h
  · have hp : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hi : inner ℝ v (Complex.exp (θ * Complex.I) • v) = Real.cos θ * (‖v‖ * ‖v‖) := by
      rw [PiLp.inner_apply, ← sq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.inner, PiLp.smul_apply, smul_eq_mul, mul_assoc, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    rw [angle, hn, hi, mul_div_cancel_right₀ _ (mul_ne_zero hp hp), ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) h]
  · exact (angle_le_pi _ _).trans h

/-! ### The two homotopies -/

theorem hasWinding_one : HasWinding (fun _ ↦ 1) 0 := ⟨.const _ 0, by simp, by simp⟩

omit [Fintype ι] in
@[fun_prop]
theorem continuous_lp {T : Type*} [TopologicalSpace T] {f : T → ℝ} {A : T → Matrix ι ι ℂ}
    (hf : Continuous f) (hA : Continuous A) : Continuous fun x ↦ lp (f x) (A x) := by
  unfold lp; fun_prop

omit [Fintype ι] in
theorem lp_zero (A : Matrix ι ι ℂ) : lp 0 A = 1 := by simp [lp]

omit [Fintype ι] in
theorem lp_one (A : Matrix ι ι ℂ) : lp 1 A = A := by simp [lp]

omit [Fintype ι] in
theorem lp_self_one (t : ℝ) : lp t (1 : Matrix ι ι ℂ) = 1 := by
  rw [lp, ← add_smul]; simp

theorem det_lp_conj {V : Matrix ι ι ℂ} (hV : V ∈ unitaryGroup ι ℂ) (s : ℝ) (X : Matrix ι ι ℂ) :
    (lp s (V * X * star V)).det = (lp s X).det := by
  have h := mem_unitaryGroup_iff.1 hV
  have e : lp s (V * X * star V) = V * lp s X * star V := by
    simp only [lp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h]
  rw [e, det_mul_right_comm, h, one_mul]

/-- First homotopy: contract the factors to the identity. The loops of `Y X'` and `X Y'` have the
same winding, if `X'` is conjugate to `X` and `Y'` to `Y`. -/
theorem hasWinding_ratio {X X' Y Y' : Matrix ι ι ℂ} {α β : ℝ} (hX : Arc X α) (hX' : Arc X' α)
    (hY : Arc Y β) (hY' : Arc Y' β) (h : α + β < Real.pi) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (dX : ∀ s, (lp s X').det = (lp s X).det) (dY : ∀ s, (lp s Y').det = (lp s Y).det) :
    HasWinding (fun t : I ↦ (lp t (Y * X')).det / (lp t (X * Y')).det) 0 := by
  have n1 : ∀ p : I × I, (lp p.2 (lp p.1 Y * lp p.1 X')).det ≠ 0 := fun p ↦
    ((((hY.lp (by linarith) p.1.2.1 p.1.2.2).mul (hX'.lp (by linarith) p.1.2.1 p.1.2.2)).lp
      (by linarith) p.2.2.1 p.2.2.2)).det_ne_zero
  have n2 : ∀ p : I × I, (lp p.2 (lp p.1 X * lp p.1 Y')).det ≠ 0 := fun p ↦
    ((((hX.lp (by linarith) p.1.2.1 p.1.2.2).mul (hY'.lp (by linarith) p.1.2.1 p.1.2.2)).lp
      h p.2.2.1 p.2.2.2)).det_ne_zero
  obtain ⟨k, h0, h1⟩ := exists_hasWinding_of_homotopy
    ⟨fun p ↦ (lp p.2 (lp p.1 Y * lp p.1 X')).det / (lp p.2 (lp p.1 X * lp p.1 Y')).det,
      Continuous.div (by fun_prop) (by fun_prop) n2⟩
    (fun p ↦ div_ne_zero (n1 p) (n2 p))
    (fun s ↦ by
      have h1 : (lp (s : ℝ) X).det * (lp (s : ℝ) Y).det ≠ 0 := by
        have := n2 (s, 1)
        simpa [lp_one, dY] using this
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, lp_zero, lp_one,
        det_mul, dX, dY, det_one, div_one]
      rw [mul_comm, div_self h1])
  have hk : k = 0 := h0.unique (by simpa [lp_zero, lp_self_one] using hasWinding_one)
  subst hk
  simpa [lp_one] using h1

/-- Second homotopy: rotate `M` to `ωM`. If `ωⁿ = 1`, this adds one turn. -/
theorem hasWinding_ratio_rotate {M : Matrix ι ι ℂ} {γ φ : ℝ} (hφ : 0 ≤ φ) (hM : Arc M γ)
    (hM' : Arc (Complex.exp (φ * Complex.I) • M) γ) (h : γ + φ / 2 < Real.pi)
    (hn : Fintype.card ι * φ = 2 * Real.pi) :
    HasWinding (fun t : I ↦ (lp t (Complex.exp (φ * Complex.I) • M)).det / (lp t M).det) 1 := by
  have key : ∀ s : I, Arc (Complex.exp (((s * φ : ℝ) : ℂ) * Complex.I) • M) (φ / 2 + γ) := by
    intro s
    have hs := s.2.1
    have hs' := s.2.2
    rcases le_total (s : ℝ) (1 / 2) with h2 | h2
    · have a := (arc_smul_one (ι := ι) (s * φ)).mul hM
      rw [smul_mul_assoc, one_mul] at a
      refine fun v hv ↦ ⟨(a v hv).1, (a v hv).2.trans ?_⟩
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · have a := (arc_smul_one (ι := ι) (s * φ - φ)).mul hM'
      rw [smul_mul_assoc, one_mul, smul_smul, ← Complex.exp_add] at a
      have e : (((s * φ - φ : ℝ) : ℂ) * Complex.I + φ * Complex.I) =
          ((s * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e] at a
      refine fun v hv ↦ ⟨(a v hv).1, (a v hv).2.trans ?_⟩
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
  have n1 : ∀ p : I × I,
      (lp p.2 (Complex.exp (((p.1 * φ : ℝ) : ℂ) * Complex.I) • M)).det ≠ 0 := fun p ↦
    ((key p.1).lp (by linarith) p.2.2.1 p.2.2.2).det_ne_zero
  have n2 : ∀ p : I × I, (lp p.2 M).det ≠ 0 := fun p ↦
    (hM.lp (by linarith) p.2.2.1 p.2.2.2).det_ne_zero
  obtain ⟨k, h0, θ, h1, h1'⟩ := exists_hasWinding_of_homotopy
    ⟨fun p ↦ (lp p.2 (Complex.exp (((p.1 * φ : ℝ) : ℂ) * Complex.I) • M)).det / (lp p.2 M).det *
        Complex.exp (-(2 * Real.pi * Complex.I * p.1 * p.2)),
      (Continuous.div (by fun_prop) (by fun_prop) n2).mul (by fun_prop)⟩
    (fun p ↦ mul_ne_zero (div_ne_zero (n1 p) (n2 p)) (Complex.exp_ne_zero _))
    (fun s ↦ by
      have hd : M.det ≠ 0 := hM.det_ne_zero
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, lp_zero, lp_one,
        det_smul, det_one, div_one]
      rw [mul_div_cancel_right₀ _ hd, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      have hn' : (Fintype.card ι : ℂ) * φ = 2 * Real.pi := by exact_mod_cast hn
      have e : (Fintype.card ι : ℂ) * (((s * φ : ℝ) : ℂ) * Complex.I) +
          -(2 * Real.pi * Complex.I * s * (1 : ℝ)) = 0 := by
        push_cast; linear_combination (s : ℂ) * Complex.I * hn'
      rw [e]; simp)
  have hk : k = 0 := h0.unique (by
    have : ∀ t : I, (lp (t : ℝ) M).det ≠ 0 := fun t ↦ n2 (0, t)
    simpa [this] using hasWinding_one)
  subst hk
  refine ⟨θ + ⟨fun t : I ↦ 2 * Real.pi * Complex.I * (t : ℝ), by fun_prop⟩, fun t ↦ ?_, ?_⟩
  · rw [_root_.add_apply, Complex.exp_add, h1]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul, Complex.ofReal_one, mul_one]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · simp only [_root_.add_apply, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one]
    push_cast at h1' ⊢
    linear_combination h1'

/-- **Arc bound.** Let `ΩS = e^{iφ}SΩ` with `nφ = 2π`, where `n` is the size of the matrices. If the
unitaries `U` and `V` commute, then `π - φ/2 ≤ 2 arcsin (‖U - S‖/2) + 2 arcsin (‖V - Ω‖/2)`. -/
theorem arc_bound {S Ω U V : Matrix ι ι ℂ} {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : Fintype.card ι * φ = 2 * Real.pi)
    (hS : S ∈ unitaryGroup ι ℂ) (hΩ : Ω ∈ unitaryGroup ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (hV : V ∈ unitaryGroup ι ℂ) (hW : Ω * S = Complex.exp (φ * Complex.I) • (S * Ω))
    (hUV : Commute U V) :
    Real.pi - φ / 2 ≤ 2 * Real.arcsin (‖U - S‖ / 2) + 2 * Real.arcsin (‖V - Ω‖ / 2) := by
  by_contra! h
  have uU := mem_unitaryGroup_iff.1 hU
  have uV := mem_unitaryGroup_iff.1 hV
  have uU' := mem_unitaryGroup_iff'.1 hU
  have uV' := mem_unitaryGroup_iff'.1 hV
  have sU := Unitary.star_mem hU
  have sV := Unitary.star_mem hV
  have dist : ∀ {A B : Matrix ι ι ℂ}, B ∈ unitaryGroup ι ℂ → ‖A * star B - 1‖ = ‖B - A‖ := by
    intro A B hB
    rw [← mem_unitaryGroup_iff.1 hB, ← sub_mul,
      CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB), norm_sub_rev]
  have dconj : ∀ {A B : Matrix ι ι ℂ}, B ∈ unitaryGroup ι ℂ →
      ‖B * A * star B - 1‖ = ‖A - 1‖ := by
    intro A B hB
    have e : B * A * star B - 1 = B * (A - 1) * star B := by
      rw [mul_sub, sub_mul, mul_one, mem_unitaryGroup_iff.1 hB]
    rw [e, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB),
      CStarRing.norm_mem_unitary_mul _ hB]
  have mX := mul_mem hS sU
  have mY := mul_mem hΩ sV
  have hX := arc_of_mem_unitary mX
  have hY := arc_of_mem_unitary mY
  have hX' := arc_of_mem_unitary (mul_mem (mul_mem hV mX) sV)
  have hY' := arc_of_mem_unitary (mul_mem (mul_mem hU mY) sU)
  rw [dconj hV, dist hU] at hX'
  rw [dconj hU, dist hV] at hY'
  rw [dist hU] at hX
  rw [dist hV] at hY
  have hc : star U * star V = star V * star U := by rw [← star_mul, ← star_mul, hUV.eq]
  have rel : (Ω * star V) * (V * (S * star U) * star V) =
      Complex.exp (φ * Complex.I) • ((S * star U) * (U * (Ω * star V) * star U)) := by
    calc (Ω * star V) * (V * (S * star U) * star V)
        = Ω * (star V * V) * S * (star U * star V) := by simp only [mul_assoc]
      _ = Complex.exp (φ * Complex.I) • (S * Ω * (star V * star U)) := by
        rw [uV', mul_one, hW, hc, smul_mul_assoc]
      _ = Complex.exp (φ * Complex.I) • (S * (star U * U) * Ω * (star V * star U)) := by
        rw [uU', mul_one]
      _ = _ := by simp only [mul_assoc]
  have p : 0 ≤ 2 * Real.arcsin (‖U - S‖ / 2) :=
    mul_nonneg two_pos.le (Real.arcsin_nonneg.2 (by positivity))
  have q : 0 ≤ 2 * Real.arcsin (‖V - Ω‖ / 2) :=
    mul_nonneg two_pos.le (Real.arcsin_nonneg.2 (by positivity))
  have w0 := hasWinding_ratio hX hX' hY hY' (by linarith) p q
    (fun s ↦ det_lp_conj hV s _) (fun s ↦ det_lp_conj hU s _)
  rw [rel] at w0
  have a' := hY.mul hX'
  rw [rel, add_comm] at a'
  have w1 := hasWinding_ratio_rotate hφ (hX.mul hY') a' (by linarith) hn
  exact absurd (w0.unique w1) (by norm_num)

end VoiculescuUnitaries
