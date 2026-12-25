/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Grading

/-!
# Locally nilpotent derivations kill `x` when `n ≥ 2`

Let `E` be a locally nilpotent derivation of `Coord P n`, where `n ≥ 2` and `P` has degree at least
`2`. A homogeneous locally nilpotent derivation of degree `d ≤ 0` is zero. We apply this to the
lowest part of `E`, and conclude that `E` raises degrees by at least one. Then `x` divides `E x`,
and `E x = 0`.
-/

public section

open Polynomial

namespace DanielewskiSurfaces

variable {P : ℂ[X]} {n : ℕ}

theorem der_rel (E : Derivation ℂ (Coord P n) (Coord P n)) :
    gx P n ^ n * E (gy P n) + gy P n * (n * gx P n ^ (n - 1) * E (gx P n)) =
      aeval (gz P n) (derivative P) * E (gz P n) := by
  have h := congrArg E (rel P n)
  simp only [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval,
    smul_eq_mul, nsmul_eq_mul] at h
  linear_combination h

/-- A homogeneous locally nilpotent derivation of degree `d ≤ 0` is zero. -/
theorem homogeneous_eq_zero (hP : 2 ≤ P.natDegree) (hn : 2 ≤ n) {d : ℤ} (hd : d ≤ 0)
    {F : Derivation ℂ (Coord P n) (Coord P n)} (hF : LocallyNilpotent F)
    (hg : ∀ i, ∀ a ∈ Gr P n i, F a ∈ Gr P n (i + d)) : F = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have := coord_isDomain hP0 n
  have hch : CharZero (Coord P n) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have hP' : aeval (gz P n) (derivative P) ≠ 0 :=
    aeval_gz_ne_zero fun h => by rw [derivative_eq_zero] at h; omega
  have hy : F (gy P n) = 0 :=
    eq_zero_of_dvd hF (gy_dvd (by omega) (by omega) (hg _ _ gy_mem))
  have hr := der_rel F
  rw [hy, mul_zero, zero_add] at hr
  -- it is enough to kill one of `x` and `z`
  have hxz : F (gx P n) = 0 → F (gz P n) = 0 := by
    intro h
    rw [h, mul_zero, mul_zero] at hr
    exact (mul_eq_zero.1 hr.symm).resolve_left hP'
  have hzx : F (gz P n) = 0 → F (gx P n) = 0 := by
    intro h
    rw [h, mul_zero] at hr
    have h1 : (n : Coord P n) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left (gy_ne_zero hP0))).resolve_left
      (mul_ne_zero h1 (pow_ne_zero _ gx_ne_zero))
  have hx : F (gx P n) = 0 := by
    by_cases h : 0 < 1 + d ∨ ¬ (n : ℤ) ∣ 1 + d
    · exact eq_zero_of_dvd hF (gx_dvd h (hg _ _ gx_mem))
    · push Not at h
      apply hzx
      by_contra h0
      have hdv := gx_pow_dvd (by rw [zero_add, add_comm]; exact h.2) (hg _ _ gz_mem)
      obtain ⟨b, hb⟩ := hdv
      have hb0 : b ≠ 0 := by rintro rfl; exact h0 (by simpa using hb)
      have h1 := gr_apply hF h0
      rw [hb, gr_mul hF (pow_ne_zero _ gx_ne_zero) hb0, gr_pow] at h1
      -- `n deg x = deg P * deg z`
      have h2 : n * gr hF (gx P n) = P.natDegree * gr hF (gz P n) := by
        have e := gr_mul hF (pow_ne_zero n (gx_ne_zero (P := P) (n := n))) (gy_ne_zero hP0)
        rw [(gr_eq_zero hF).2 hy, gr_pow, rel, add_zero, gr_aeval] at e
        exact e.symm
      have h3 : 2 * gr hF (gz P n) ≤ n * gr hF (gx P n) := h2 ▸ Nat.mul_le_mul_right _ hP
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [show k + 2 - 1 = k + 1 from rfl] at h1
      nlinarith
  exact der_ext hx hy (hxz hx)

/-- For `n ≥ 2` every locally nilpotent derivation of `Coord P n` kills `x`. -/
theorem apply_gx (hP : 2 ≤ P.natDegree) (hn : 2 ≤ n)
    {E : Derivation ℂ (Coord P n) (Coord P n)} (hE : LocallyNilpotent E) :
    E (gx P n) = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have := coord_isDomain hP0 n
  have h1 : Raises E 1 := by
    obtain ⟨d, hd⟩ := exists_raises E
    rcases le_total 1 d with h | h
    · exact fun i a ha => W_anti (by omega) (hd i a ha)
    · have key : ∀ m : ℕ, d + m ≤ 1 → Raises E (d + m) := by
        intro m
        induction m with
        | zero => intro _; simpa using hd
        | succ m ih =>
          intro hm
          push_cast at hm
          have h' := ih (by omega)
          have := raises_succ h' (homogeneous_eq_zero hP hn (by omega) (h'.locallyNilpotent hE)
            fun i a ha => comp_mem E _ ha)
          convert this using 1
          push_cast; ring
      have := key (1 - d).toNat (by omega)
      convert this using 1
      omega
  apply eq_zero_of_dvd hE
  have h2 := h1 1 _ gx_mem
  rw [← Ideal.mem_span_singleton]
  refine mem_of_pr_mem ((Ideal.span {gx P n}).restrictScalars ℂ) fun i => ?_
  change pr i (E (gx P n)) ∈ Ideal.span {gx P n}
  by_cases hi : i < 1 + 1
  · rw [h2 i hi]; exact zero_mem _
  · exact Ideal.mem_span_singleton.2 (gx_dvd (Or.inl (by omega)) (pr_mem i _))

end DanielewskiSurfaces
