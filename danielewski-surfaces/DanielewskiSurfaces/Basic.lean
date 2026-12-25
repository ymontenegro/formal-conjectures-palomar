/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Tactic

/-!
# Coordinate rings of the surfaces `xⁿ y = P(z)`

Definitions, the universal property, and the fact that these rings are domains.
-/

@[expose] public section

open Polynomial

namespace DanielewskiSurfaces

/-- The coordinate ring over `ℂ` of the surface `xⁿ y = P(z)`. The variables `x`, `y`, `z` are
`X 0`, `X 1`, `X 2`. -/
abbrev Coord (P : ℂ[X]) (n : ℕ) : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ Ideal.span
    {(MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - aeval (MvPolynomial.X 2) P :
      MvPolynomial (Fin 3) ℂ)}

/-- The coordinate ring over `ℂ` of the surface `xⁿ y = z² - 1`. -/
abbrev ClassicalCoord (n : ℕ) : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ Ideal.span
    {(MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - (MvPolynomial.X 2 ^ 2 - 1) :
      MvPolynomial (Fin 3) ℂ)}

/-- A derivation is locally nilpotent if each element is killed by some iterate. -/
def LocallyNilpotent {A : Type*} [CommRing A] [Algebra ℂ A] (E : Derivation ℂ A A) : Prop :=
  ∀ a, ∃ k : ℕ, E^[k] a = 0

/-- The Makar-Limanov invariant: the intersection of the kernels of all locally nilpotent
derivations. -/
def makarLimanov (A : Type*) [CommRing A] [Algebra ℂ A] : Subalgebra ℂ A where
  carrier := {a | ∀ E : Derivation ℂ A A, LocallyNilpotent E → E a = 0}
  mul_mem' := fun ha hb E hE => by rw [E.leibniz, ha E hE, hb E hE, smul_zero, smul_zero, add_zero]
  add_mem' := fun ha hb E hE => by rw [map_add, ha E hE, hb E hE, add_zero]
  algebraMap_mem' := fun r E _ => E.map_algebraMap r

variable {P : ℂ[X]} {n : ℕ}

/-- The quotient map. -/
noncomputable abbrev quot (P : ℂ[X]) (n : ℕ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Coord P n :=
  Ideal.Quotient.mkₐ ℂ _

/-- The class of `x`. -/
noncomputable def gx (P : ℂ[X]) (n : ℕ) : Coord P n := quot P n (MvPolynomial.X 0)
/-- The class of `y`. -/
noncomputable def gy (P : ℂ[X]) (n : ℕ) : Coord P n := quot P n (MvPolynomial.X 1)
/-- The class of `z`. -/
noncomputable def gz (P : ℂ[X]) (n : ℕ) : Coord P n := quot P n (MvPolynomial.X 2)

theorem quot_surjective : Function.Surjective (quot P n) :=
  Ideal.Quotient.mkₐ_surjective ℂ _

theorem quot_rel : quot P n
    (MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - aeval (MvPolynomial.X 2) P) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

theorem quot_aeval (p : ℂ[X]) : quot P n (aeval (MvPolynomial.X 2) p) = aeval (gz P n) p :=
  (Polynomial.aeval_algHom_apply (quot P n) _ p).symm

theorem rel (P : ℂ[X]) (n : ℕ) : gx P n ^ n * gy P n = aeval (gz P n) P := by
  have h := quot_rel (P := P) (n := n)
  rw [map_sub, map_mul, map_pow, quot_aeval] at h
  exact sub_eq_zero.1 h

section lift

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- Universal property: a morphism from `Coord P n` is a solution of the equation. -/
noncomputable def lift (x y z : B) (h : x ^ n * y = aeval z P) : Coord P n →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![x, y, z]) (by
    intro a ha
    have : Ideal.span {(MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - aeval (MvPolynomial.X 2) P :
        MvPolynomial (Fin 3) ℂ)} ≤ RingHom.ker
          (MvPolynomial.aeval ![x, y, z] : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] B).toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change MvPolynomial.aeval ![x, y, z] _ = 0
      rw [map_sub, ← Polynomial.aeval_algHom_apply]
      simp [h]
    exact this ha)

variable {x y z : B} (h : x ^ n * y = aeval z P)

@[simp] theorem lift_gx : lift x y z h (gx P n) = x := by
  change MvPolynomial.aeval ![x, y, z] (MvPolynomial.X 0) = x; simp
@[simp] theorem lift_gy : lift x y z h (gy P n) = y := by
  change MvPolynomial.aeval ![x, y, z] (MvPolynomial.X 1) = y; simp
@[simp] theorem lift_gz : lift x y z h (gz P n) = z := by
  change MvPolynomial.aeval ![x, y, z] (MvPolynomial.X 2) = z; simp

end lift

theorem adjoin_eq_top (P : ℂ[X]) (n : ℕ) :
    Algebra.adjoin ℂ {gx P n, gy P n, gz P n} = ⊤ := by
  have h := MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin 3)
  have h2 := congrArg (Subalgebra.map (quot P n)) h
  rw [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top _).2 quot_surjective] at h2
  rw [← h2]
  congr 1
  ext a
  simp [Set.mem_image, Fin.exists_fin_succ, gx, gy, gz, eq_comm]

theorem hom_ext {B : Type*} [Semiring B] [Algebra ℂ B] {f g : Coord P n →ₐ[ℂ] B}
    (hx : f (gx P n) = g (gx P n)) (hy : f (gy P n) = g (gy P n))
    (hz : f (gz P n) = g (gz P n)) : f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_eq_top P n)
  rintro a (rfl | rfl | rfl)
  exacts [hx, hy, hz]

theorem der_ext {D E : Derivation ℂ (Coord P n) (Coord P n)} (hx : D (gx P n) = E (gx P n))
    (hy : D (gy P n) = E (gy P n)) (hz : D (gz P n) = E (gz P n)) : D = E := by
  apply Derivation.ext_of_adjoin_eq_top _ (adjoin_eq_top P n)
  rintro a (rfl | rfl | rfl)
  exacts [hx, hy, hz]

theorem coord_isDomain (hP : P ≠ 0) (n : ℕ) : IsDomain (Coord P n) := by
  have hv : ∀ i : Fin 3, i ≠ 2 →
      i ∉ (aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) P).vars := by
    intro i hi h
    have h1 : aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) P ∈
        MvPolynomial.supported ℂ {(2 : Fin 3)} := by
      rw [MvPolynomial.supported, Set.image_singleton]
      exact Polynomial.aeval_mem_adjoin_singleton ℂ _
    exact hi (MvPolynomial.mem_supported.1 h1 h)
  have hirr : Irreducible (MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - aeval (MvPolynomial.X 2) P :
      MvPolynomial (Fin 3) ℂ) := by
    rw [sub_eq_add_neg]
    apply MvPolynomial.irreducible_mul_X_add
    · exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)
    · intro h
      have := MvPolynomial.vars_pow _ _ h
      simp [MvPolynomial.vars_X] at this
    · rw [MvPolynomial.vars_neg]
      exact hv 1 (by decide)
    · apply IsRelPrime.pow_left
      rw [(MvPolynomial.prime_X (R := ℂ) (i := (0 : Fin 3))).irreducible.isRelPrime_iff_not_dvd]
      rintro ⟨q, hq⟩
      have := congrArg (MvPolynomial.aeval ![(0 : ℂ[X]), 0, X]) hq
      rw [map_neg, ← Polynomial.aeval_algHom_apply, map_mul] at this
      simp [hP] at this
  have hp := hirr.prime
  rw [← Ideal.span_singleton_prime hp.ne_zero] at hp
  exact Ideal.Quotient.isDomain _

/-- The curve `(t, 0, e)` for a root `e` of `P`. -/
noncomputable def atRoot (P : ℂ[X]) (n : ℕ) (e : ℂ) (he : P.eval e = 0) : Coord P n →ₐ[ℂ] ℂ[X] :=
  lift X 0 (algebraMap ℂ _ e) (by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, he]; simp)

@[simp] theorem atRoot_gx (e : ℂ) (he) : atRoot P n e he (gx P n) = X := lift_gx _
@[simp] theorem atRoot_gy (e : ℂ) (he) : atRoot P n e he (gy P n) = 0 := lift_gy _
@[simp] theorem atRoot_gz (e : ℂ) (he) : atRoot P n e he (gz P n) = algebraMap ℂ _ e := lift_gz _

theorem atRoot_aeval (e : ℂ) (he) (p : ℂ[X]) : atRoot P n e he (aeval (gx P n) p) = p := by
  rw [← Polynomial.aeval_algHom_apply]; simp

/-- The curve `(1, P(t), t)`. -/
noncomputable def atOne (P : ℂ[X]) (n : ℕ) : Coord P n →ₐ[ℂ] ℂ[X] := lift 1 P X (by simp)

theorem gx_ne_zero : gx P n ≠ 0 := fun h => by
  have := congrArg (atOne P n) h
  simp [atOne] at this

theorem gy_ne_zero (hP : P ≠ 0) : gy P n ≠ 0 := fun h => by
  have := congrArg (atOne P n) h
  simp [atOne, hP] at this

theorem aeval_gz_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : aeval (gz P n) p ≠ 0 := fun h => by
  have := congrArg (atOne P n) h
  rw [← Polynomial.aeval_algHom_apply] at this
  simp [atOne, hp] at this

end DanielewskiSurfaces
