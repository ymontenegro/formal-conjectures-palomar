/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Degree
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The derivation `x ↦ 0`, `y ↦ P'(z)`, `z ↦ xⁿ`

It is locally nilpotent and its kernel is `ℂ[x]`.
-/

@[expose] public section

open Polynomial

namespace DanielewskiSurfaces

variable {P : ℂ[X]} {n : ℕ}

/-- The derivation `x ↦ 0`, `y ↦ P'(z)`, `z ↦ xⁿ` of the polynomial ring. -/
noncomputable abbrev derPol (P : ℂ[X]) (n : ℕ) :
    Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ) :=
  MvPolynomial.mkDerivation ℂ
    ![0, aeval (MvPolynomial.X 2) (derivative P), MvPolynomial.X 0 ^ n]

theorem derPol_ker (p : MvPolynomial (Fin 3) ℂ) (hp : quot P n p = 0) :
    quot P n (derPol P n p) = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
  have h0 : derPol P n
      (MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - aeval (MvPolynomial.X 2) P) = 0 := by
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval,
      MvPolynomial.mkDerivation_X, smul_eq_mul, nsmul_eq_mul]
    simp
    ring
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, map_mul, quot_rel, zero_mul]

/-- The derivation `x ↦ 0`, `y ↦ P'(z)`, `z ↦ xⁿ` of `Coord P n`. -/
noncomputable def der (P : ℂ[X]) (n : ℕ) : Derivation ℂ (Coord P n) (Coord P n) :=
  Derivation.liftOfSurjective (quot_surjective (P := P) (n := n)) (d := derPol P n) derPol_ker

@[simp] theorem der_gx : der P n (gx P n) = 0 := by
  rw [der, gx, Derivation.liftOfSurjective_apply]; simp
theorem der_gy : der P n (gy P n) = aeval (gz P n) (derivative P) := by
  rw [der, gy, Derivation.liftOfSurjective_apply, derPol, MvPolynomial.mkDerivation_X]
  exact quot_aeval _
theorem der_gz : der P n (gz P n) = gx P n ^ n := by
  rw [der, gz, Derivation.liftOfSurjective_apply]; simp [gx]

theorem apply_aeval {E : Derivation ℂ (Coord P n) (Coord P n)} (h : E (gx P n) = 0) (p : ℂ[X]) :
    E (aeval (gx P n) p) = 0 := by
  rw [Derivation.map_aeval, h, smul_zero]

theorem der_gx_pow (k : ℕ) : der P n (gx P n ^ k) = 0 := by
  have := apply_aeval (der_gx (P := P) (n := n)) (X ^ k)
  rwa [map_pow, aeval_X] at this

theorem der_locallyNilpotent : LocallyNilpotent (der P n) := by
  have hz : gz P n ∈ nilSubalgebra (der P n) := by
    apply mem_nilSubalgebra_of_apply
    rw [der_gz]
    exact ⟨1, der_gx_pow n⟩
  apply locallyNilpotent_of_adjoin _ _ (adjoin_eq_top P n)
  rintro a (rfl | rfl | rfl)
  · exact ⟨1, der_gx⟩
  · apply mem_nilSubalgebra_of_apply
    rw [der_gy]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hz)
      (Polynomial.aeval_mem_adjoin_singleton ℂ _)
  · exact hz

/-- The polynomials in `x` and `z`. -/
noncomputable def pol (P : ℂ[X]) (n : ℕ) : ℂ[X][X] →+* Coord P n :=
  eval₂RingHom (aeval (gx P n) : ℂ[X] →ₐ[ℂ] Coord P n).toRingHom (gz P n)

@[simp] theorem pol_C (c : ℂ[X]) : pol P n (C c) = aeval (gx P n) c := by simp [pol]
@[simp] theorem pol_X : pol P n X = gz P n := by simp [pol]

theorem pol_map (p : ℂ[X]) : pol P n (p.map C) = aeval (gz P n) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add]
  | monomial k c =>
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, pol_C, pol_X, aeval_C,
      aeval_monomial]

theorem pol_injective : Function.Injective (pol P n) := by
  let K := FractionRing ℂ[X]
  let t : K := algebraMap ℂ[X] K X
  have ht : t ≠ 0 := by simp [t]
  let f : Coord P n →ₐ[ℂ] K[X] := lift (C t) (C (t ^ n)⁻¹ * aeval X P) X (by
    rw [← mul_assoc, ← C_pow, ← C_mul, mul_inv_cancel₀ (pow_ne_zero _ ht), C_1, one_mul])
  have h : f.toRingHom.comp (pol P n) = mapRingHom (algebraMap ℂ[X] K) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c
        have : pol P n (C (C c)) = algebraMap ℂ _ c := by simp
        have h2 : f (algebraMap ℂ _ c) = algebraMap ℂ _ c := f.commutes c
        simp only [RingHom.comp_apply, this]
        change (f (algebraMap ℂ _ c)).coeff _ = _
        rw [h2]
        simp only [coe_mapRingHom, map_C]
        rfl
      · simp [f, t]
    · simp [f]
  have hi : Function.Injective (mapRingHom (algebraMap ℂ[X] K)) :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  rw [← h] at hi
  exact Function.Injective.of_comp hi

theorem exists_pow_mul (a : Coord P n) :
    ∃ (N : ℕ) (p : ℂ[X][X]), gx P n ^ N * a = pol P n p := by
  have ha : a ∈ Algebra.adjoin ℂ {gx P n, gy P n, gz P n} := adjoin_eq_top P n ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, C X, by simp⟩
    · exact ⟨n, P.map C, by rw [rel, pol_map]⟩
    · exact ⟨0, X, by simp⟩
  | algebraMap r => exact ⟨0, C (C r), by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, p, hp⟩ := ha
    obtain ⟨M, q, hq⟩ := hb
    exact ⟨N + M, C (X ^ M) * p + C (X ^ N) * q, by simp [← hp, ← hq]; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨N, p, hp⟩ := ha
    obtain ⟨M, q, hq⟩ := hb
    exact ⟨N + M, p * q, by rw [map_mul, ← hp, ← hq]; ring⟩

theorem der_pol (p : ℂ[X][X]) : der P n (pol P n p) = gx P n ^ n * pol P n (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | monomial k c =>
    rw [derivative_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, pol_C, pol_X, Derivation.leibniz, Derivation.leibniz_pow, der_gz,
      apply_aeval der_gx, smul_eq_mul, nsmul_eq_mul, map_natCast]
    ring

theorem exists_root (hP : P.natDegree ≠ 0) : ∃ e, P.eval e = 0 :=
  IsAlgClosed.exists_root P fun h => hP (natDegree_eq_of_degree_eq_some h)

theorem aeval_gx_injective (hP : P.natDegree ≠ 0) :
    Function.Injective (aeval (gx P n) : ℂ[X] → Coord P n) := fun p q h => by
  obtain ⟨e, he⟩ := exists_root hP
  have := congrArg (atRoot P n e he) h
  rwa [atRoot_aeval, atRoot_aeval] at this

/-- The kernel of `der P n` is `ℂ[x]`. -/
theorem ker_der (hP : P.natDegree ≠ 0) {a : Coord P n} (h : der P n a = 0) :
    ∃ p : ℂ[X], a = aeval (gx P n) p := by
  have := coord_isDomain (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hP)) n
  obtain ⟨e, he⟩ := exists_root hP
  obtain ⟨N, p, hp⟩ := exists_pow_mul a
  have h1 : der P n (pol P n p) = 0 := by
    rw [← hp, Derivation.leibniz, h, smul_zero, zero_add, der_gx_pow, smul_zero]
  rw [der_pol] at h1
  have h2 : pol P n (derivative p) = 0 :=
    (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ gx_ne_zero)
  have h3 : derivative p = 0 := pol_injective (h2.trans (map_zero _).symm)
  rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h3), pol_C] at hp
  have h4 := congrArg (atRoot P n e he) hp
  rw [atRoot_aeval, map_mul, map_pow, atRoot_gx] at h4
  refine ⟨atRoot P n e he a, mul_left_cancel₀ (pow_ne_zero N gx_ne_zero) ?_⟩
  rw [hp, ← h4, map_mul, map_pow, aeval_X]

/-! ### Transport by an isomorphism -/

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Transport of a derivation by an isomorphism. -/
noncomputable def conj (φ : A ≃ₐ[ℂ] B) (D : Derivation ℂ A A) : Derivation ℂ B B :=
  Derivation.mk' (φ.toLinearMap ∘ₗ (D : A →ₗ[ℂ] A) ∘ₗ φ.symm.toLinearMap) (by
    intro a b
    simp [Derivation.leibniz])

theorem conj_apply (φ : A ≃ₐ[ℂ] B) (D : Derivation ℂ A A) (b : B) :
    conj φ D b = φ (D (φ.symm b)) := rfl

theorem conj_locallyNilpotent (φ : A ≃ₐ[ℂ] B) {D : Derivation ℂ A A} (h : LocallyNilpotent D) :
    LocallyNilpotent (conj φ D) := by
  intro b
  obtain ⟨k, hk⟩ := h (φ.symm b)
  have key : ∀ k : ℕ, (conj φ D)^[k] b = φ (D^[k] (φ.symm b)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conj_apply,
        φ.symm_apply_apply]
  exact ⟨k, by rw [key, hk, map_zero]⟩

end DanielewskiSurfaces
