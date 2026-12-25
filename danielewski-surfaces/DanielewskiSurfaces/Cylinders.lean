/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Basic
public import Mathlib.Algebra.Polynomial.Identities

/-!
# The cylinders over `xⁿ y = P(z)` are isomorphic

For `n = k + 1` we give an isomorphism between the polynomial rings in one variable over
`Coord P (k + 1)` and `Coord P (k + 2)`. Let `S` and `T` be the variables of the two polynomial
rings, and let `v` satisfy `v P' ≡ 1` modulo `P`. The formulas are
`z₁ = z₂ + xⁿ T`, `y₁ = P(z₁) / xⁿ`, `S = (v(z₁) y₁ - T) / x`.
-/

public section

open Polynomial

namespace DanielewskiSurfaces

theorem expansion {B : Type*} [CommRing B] [Algebra ℂ B] (p : ℂ[X]) (a b : B) :
    ∃ c, aeval (a + b) p = aeval a p + aeval a (derivative p) * b + c * b ^ 2 := by
  obtain ⟨c, hc⟩ := (p.map (algebraMap ℂ B)).binom_expansion a b
  refine ⟨c, ?_⟩
  simpa only [derivative_map, eval_map_algebraMap] using hc

section maps

variable {B : Type*} [CommRing B] [Algebra ℂ B] {P u v : ℂ[X]}

/-- The elements that define the map from the cylinder of exponent `k + 1` to that of `k + 2`. -/
theorem exists_forward (huv : u * P + v * derivative P = 1) (k : ℕ) {x y z T : B}
    (h : x ^ (k + 2) * y = aeval z P) :
    ∃ y₁ S, x ^ (k + 1) * y₁ = aeval (z + x ^ (k + 1) * T) P ∧
      x * S = aeval (z + x ^ (k + 1) * T) v * y₁ - T := by
  obtain ⟨c, hc⟩ := expansion P z (x ^ (k + 1) * T)
  obtain ⟨d, hd⟩ := expansion v z (x ^ (k + 1) * T)
  have h1 := congrArg (aeval z) huv
  simp only [map_add, map_mul, map_one] at h1
  -- `v(z₁) = v(z) + x q`
  obtain ⟨q, hq⟩ : ∃ q, aeval (z + x ^ (k + 1) * T) v = aeval z v + x * q :=
    ⟨aeval z (derivative v) * x ^ k * T + d * x ^ (2 * k + 1) * T ^ 2, by rw [hd]; ring⟩
  refine ⟨x * y + aeval z (derivative P) * T + c * x ^ (k + 1) * T ^ 2,
    aeval z v * (y + c * x ^ k * T ^ 2)
      + q * (x * y + aeval z (derivative P) * T + c * x ^ (k + 1) * T ^ 2)
      - aeval z u * x ^ (k + 1) * y * T, ?_, ?_⟩
  · rw [hc, ← h]; ring
  · rw [hq]
    linear_combination (-T) * h1 - aeval z u * T * h

/-- The elements that define the inverse map. -/
theorem exists_backward (huv : u * P + v * derivative P = 1) (k : ℕ) {x y z S : B}
    (h : x ^ (k + 1) * y = aeval z P) :
    ∃ y₂, x ^ (k + 2) * y₂ = aeval (z - x ^ (k + 1) * (aeval z v * y - x * S)) P := by
  obtain ⟨c, hc⟩ := expansion P z (-(x ^ (k + 1) * (aeval z v * y - x * S)))
  have h1 := congrArg (aeval z) huv
  simp only [map_add, map_mul, map_one] at h1
  refine ⟨aeval z u * x ^ k * y ^ 2 + aeval z (derivative P) * S
    + c * x ^ k * (aeval z v * y - x * S) ^ 2, ?_⟩
  rw [show z - x ^ (k + 1) * (aeval z v * y - x * S) =
    z + -(x ^ (k + 1) * (aeval z v * y - x * S)) from sub_eq_add_neg _ _, hc]
  linear_combination (x ^ (k + 1) * y * aeval z u + 1) * h + x ^ (k + 1) * y * h1

end maps

variable {P : ℂ[X]}

theorem relC (P : ℂ[X]) (n : ℕ) :
    (C (gx P n) : (Coord P n)[X]) ^ n * C (gy P n) = aeval (C (gz P n)) P := by
  rw [← C_pow, ← C_mul, rel]
  exact (Polynomial.aeval_algHom_apply (CAlgHom : Coord P n →ₐ[ℂ] (Coord P n)[X]) _ P).symm

theorem eq_id {n : ℕ} (hP : P ≠ 0) (f : (Coord P n)[X] →ₐ[ℂ] (Coord P n)[X])
    (hx : f (C (gx P n)) = C (gx P n)) (hz : f (C (gz P n)) = C (gz P n)) :
    f (C (gy P n)) = C (gy P n) ∧ (f X = X → f = AlgHom.id ℂ _) := by
  have := coord_isDomain hP n
  have hy : f (C (gy P n)) = C (gy P n) := by
    have h := congrArg f (relC P n)
    rw [map_mul, map_pow, hx, ← Polynomial.aeval_algHom_apply, hz] at h
    exact mul_left_cancel₀ (pow_ne_zero n (C_ne_zero.2 gx_ne_zero)) (h.trans (relC P n).symm)
  refine ⟨hy, fun hX => ?_⟩
  apply Polynomial.algHom_ext'
  · exact hom_ext hx hy hz
  · exact hX

theorem cylinder_succ (hs : P.Separable) (k : ℕ) :
    Nonempty ((Coord P (k + 1))[X] ≃ₐ[ℂ] (Coord P (k + 2))[X]) := by
  have hP : P ≠ 0 := hs.ne_zero
  have := coord_isDomain hP (k + 1)
  have := coord_isDomain hP (k + 2)
  obtain ⟨u, v, huv⟩ := hs
  obtain ⟨y₁, S, hy₁, hS⟩ := exists_forward (T := (X : (Coord P (k + 2))[X])) huv k
    (relC P (k + 2))
  obtain ⟨y₂, hy₂⟩ := exists_backward (S := (X : (Coord P (k + 1))[X])) huv k (relC P (k + 1))
  let f : (Coord P (k + 1))[X] →ₐ[ℂ] (Coord P (k + 2))[X] := aevalTower (lift _ _ _ hy₁) S
  let g : (Coord P (k + 2))[X] →ₐ[ℂ] (Coord P (k + 1))[X] := aevalTower (lift _ _ _ hy₂)
    (aeval (C (gz P (k + 1))) v * C (gy P (k + 1)) - C (gx P (k + 1)) * X)
  have fx : f (C (gx P (k + 1))) = C (gx P (k + 2)) := by simp [f]
  have fy : f (C (gy P (k + 1))) = y₁ := by simp [f]
  have fz : f (C (gz P (k + 1))) = C (gz P (k + 2)) + C (gx P (k + 2)) ^ (k + 1) * X := by
    simp [f]
  have fX : f X = S := by simp [f]
  have gx' : g (C (gx P (k + 2))) = C (gx P (k + 1)) := by simp [g]
  have gz' : g (C (gz P (k + 2))) = C (gz P (k + 1)) - C (gx P (k + 1)) ^ (k + 1) *
      (aeval (C (gz P (k + 1))) v * C (gy P (k + 1)) - C (gx P (k + 1)) * X) := by simp [g]
  have gX : g X = aeval (C (gz P (k + 1))) v * C (gy P (k + 1)) - C (gx P (k + 1)) * X := by
    simp [g]
  have fT : f (aeval (C (gz P (k + 1))) v * C (gy P (k + 1)) - C (gx P (k + 1)) * X) = X := by
    rw [map_sub, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, fx, fy, fz, fX, hS]
    ring
  have hfg : f.comp g = AlgHom.id ℂ _ := by
    refine (eq_id hP _ ?_ ?_).2 ?_
    · rw [AlgHom.comp_apply, gx', fx]
    · rw [AlgHom.comp_apply, gz', map_sub, map_mul, map_pow, fx, fz, fT]; ring
    · rw [AlgHom.comp_apply, gX, fT]
  have hgf : g.comp f = AlgHom.id ℂ _ := by
    have hx : g.comp f (C (gx P (k + 1))) = C (gx P (k + 1)) := by
      rw [AlgHom.comp_apply, fx, gx']
    have hz : g.comp f (C (gz P (k + 1))) = C (gz P (k + 1)) := by
      rw [AlgHom.comp_apply, fz, map_add, map_mul, map_pow, gx', gz', gX]; ring
    have h := eq_id hP _ hx hz
    apply h.2
    have hy := h.1
    rw [AlgHom.comp_apply, fy] at hy
    rw [AlgHom.comp_apply, fz] at hz
    have h2 := congrArg g hS
    rw [map_mul, map_sub, map_mul, ← Polynomial.aeval_algHom_apply, hz, hy, gx', gX] at h2
    apply mul_left_cancel₀ (C_ne_zero.2 (gx_ne_zero (P := P) (n := k + 1)))
    rw [AlgHom.comp_apply, fX, h2]
    ring
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf⟩

theorem cylinders_proof (hs : P.Separable) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nonempty ((Coord P n)[X] ≃ₐ[ℂ] (Coord P m)[X]) := by
  have key : ∀ k : ℕ, Nonempty ((Coord P 1)[X] ≃ₐ[ℂ] (Coord P (k + 1))[X]) := by
    intro k
    induction k with
    | zero => exact ⟨AlgEquiv.refl⟩
    | succ k ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨e'⟩ := cylinder_succ hs k
      exact ⟨e.trans e'⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨e⟩ := key a
  obtain ⟨f⟩ := key b
  exact ⟨e.symm.trans f⟩

end DanielewskiSurfaces
