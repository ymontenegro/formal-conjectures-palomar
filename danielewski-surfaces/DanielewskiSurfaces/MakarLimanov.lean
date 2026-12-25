/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Kernel
public import DanielewskiSurfaces.Vanishing

/-!
# The Makar-Limanov invariant of `xⁿ y = P(z)`

It is `ℂ[x]` for `n ≥ 2` and `ℂ` for `n = 1`.
-/

@[expose] public section

open Polynomial

namespace DanielewskiSurfaces

variable {P : ℂ[X]} {n : ℕ}

theorem mem_makarLimanov {A : Type*} [CommRing A] [Algebra ℂ A] {a : A} :
    a ∈ makarLimanov A ↔ ∀ E : Derivation ℂ A A, LocallyNilpotent E → E a = 0 := Iff.rfl

/-- An isomorphism preserves the Makar-Limanov invariant. -/
theorem map_mem_makarLimanov {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A ≃ₐ[ℂ] B) {a : A} (ha : a ∈ makarLimanov A) : φ a ∈ makarLimanov B := by
  intro E hE
  have := ha _ (conj_locallyNilpotent φ.symm hE)
  rwa [conj_apply, AlgEquiv.symm_symm, map_eq_zero_iff φ.symm φ.symm.injective] at this

theorem gx_mem_makarLimanov (hP : 2 ≤ P.natDegree) (hn : 2 ≤ n) :
    gx P n ∈ makarLimanov (Coord P n) := fun _ hE => apply_gx hP hn hE

theorem makarLimanov_eq (hP : 2 ≤ P.natDegree) (hn : 2 ≤ n) :
    makarLimanov (Coord P n) = Algebra.adjoin ℂ {gx P n} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨p, rfl⟩ := ker_der (by omega) (ha _ der_locallyNilpotent)
    exact Polynomial.aeval_mem_adjoin_singleton ℂ _
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (gx_mem_makarLimanov hP hn))

/-- The symmetry `x ↔ y` of `x y = P(z)`. -/
noncomputable def swap (P : ℂ[X]) : Coord P 1 ≃ₐ[ℂ] Coord P 1 :=
  have h : gy P 1 ^ 1 * gx P 1 = aeval (gz P 1) P := by rw [← rel]; ring
  AlgEquiv.ofAlgHom (lift (gy P 1) (gx P 1) (gz P 1) h) (lift (gy P 1) (gx P 1) (gz P 1) h)
    (by apply hom_ext <;> simp) (by apply hom_ext <;> simp)

theorem swap_gx : swap P (gx P 1) = gy P 1 :=
  lift_gx (n := 1) (by rw [← rel]; ring)

theorem makarLimanov_one_eq (hP : P.natDegree ≠ 0) : makarLimanov (Coord P 1) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  obtain ⟨e, he⟩ := exists_root hP
  obtain ⟨p, hp⟩ := ker_der hP (ha _ der_locallyNilpotent)
  obtain ⟨q, hq⟩ := ker_der hP
    (map_mem_makarLimanov (swap P).symm ha _ der_locallyNilpotent)
  have hq' : a = aeval (gy P 1) q := by
    rw [← swap_gx, Polynomial.aeval_algHom_apply (swap P), ← hq, AlgEquiv.apply_symm_apply]
  have h3 := congrArg (atRoot P 1 e he) (hp.symm.trans hq')
  rw [atRoot_aeval, ← Polynomial.aeval_algHom_apply, atRoot_gy,
    show (0 : ℂ[X]) = algebraMap ℂ ℂ[X] 0 from (map_zero _).symm,
    Polynomial.aeval_algebraMap_apply] at h3
  rw [hp, h3]
  exact Algebra.mem_bot.2 ⟨aeval 0 q, (aeval_C _ _).symm⟩

end DanielewskiSurfaces
