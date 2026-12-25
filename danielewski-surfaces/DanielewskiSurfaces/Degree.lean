/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Basic

/-!
# The degree function of a locally nilpotent derivation

For a locally nilpotent derivation `E` the map `a ↦ ∑ Eᵏ a / k! · Tᵏ` is a morphism of algebras.
The degree in `T` of the image of `a` is the degree of `a` with respect to `E`. In a domain the
degree of a product is the sum of the degrees.
-/

@[expose] public section

open Polynomial

namespace DanielewskiSurfaces

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem iter_zero (E : Derivation ℂ A A) (k : ℕ) : E^[k] 0 = 0 :=
  Function.iterate_fixed (map_zero E) k

theorem iter_add (E : Derivation ℂ A A) (k : ℕ) (a b : A) :
    E^[k] (a + b) = E^[k] a + E^[k] b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ, Function.comp, map_add, ih]

theorem iter_ge (E : Derivation ℂ A A) {k l : ℕ} (h : k ≤ l) {a : A} (ha : E^[k] a = 0) :
    E^[l] a = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Function.iterate_add_apply, ha, iter_zero]

theorem iter_mul (E : Derivation ℂ A A) (N : ℕ) : ∀ (i j : ℕ) (a b : A), i + j = N →
    E^[i] a = 0 → E^[j] b = 0 → E^[N] (a * b) = 0 := by
  induction N with
  | zero =>
    intro i j a b h ha hb
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp_all
  | succ N ih =>
    intro i j a b h ha hb
    rcases i with _ | i
    · rw [show a = 0 from ha, zero_mul, iter_zero]
    rcases j with _ | j
    · rw [show b = 0 from hb, mul_zero, iter_zero]
    rw [Function.iterate_succ_apply, Derivation.leibniz, iter_add, smul_eq_mul, smul_eq_mul,
      ih (i + 1) j a (E b) (by omega) ha hb, ih (j + 1) i b (E a) (by omega) hb ha, add_zero]

/-- The elements killed by some iterate of a derivation form a subalgebra. -/
def nilSubalgebra (E : Derivation ℂ A A) : Subalgebra ℂ A where
  carrier := {a | ∃ k : ℕ, E^[k] a = 0}
  algebraMap_mem' r := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, by rw [iter_add, iter_ge E (by omega) hi, iter_ge E (by omega) hj, add_zero]⟩
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, iter_mul E _ i j a b rfl hi hj⟩

theorem mem_nilSubalgebra {E : Derivation ℂ A A} {a : A} :
    a ∈ nilSubalgebra E ↔ ∃ k : ℕ, E^[k] a = 0 := Iff.rfl

theorem mem_nilSubalgebra_of_apply {E : Derivation ℂ A A} {a : A} (h : E a ∈ nilSubalgebra E) :
    a ∈ nilSubalgebra E := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, hk⟩

/-- Local nilpotency can be checked on generators. -/
theorem locallyNilpotent_of_adjoin (E : Derivation ℂ A A) (s : Set A)
    (hs : Algebra.adjoin ℂ s = ⊤) (h : ∀ a ∈ s, a ∈ nilSubalgebra E) : LocallyNilpotent E := by
  intro a
  have ha : a ∈ Algebra.adjoin ℂ s := hs ▸ Algebra.mem_top
  exact Algebra.adjoin_le h ha

section expo

variable {E : Derivation ℂ A A} (hE : LocallyNilpotent E)

/-- The polynomial `∑ Eᵏ a / k! · Tᵏ`. -/
noncomputable def expo (a : A) : A[X] :=
  ∑ k ∈ Finset.range (hE a).choose, monomial k ((k.factorial : ℂ)⁻¹ • E^[k] a)

theorem coeff_expo (a : A) (k : ℕ) :
    (expo hE a).coeff k = (k.factorial : ℂ)⁻¹ • E^[k] a := by
  have h1 : (expo hE a).coeff k = ∑ i ∈ Finset.range (hE a).choose,
      if i = k then (i.factorial : ℂ)⁻¹ • E^[i] a else 0 := by
    rw [expo, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_monomial, Finsupp.single_apply]
    simp only [eq_comm]
  rw [h1, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [iter_ge E (not_lt.1 fun h' => h (Finset.mem_range.2 h')) (hE a).choose_spec, smul_zero]

theorem expo_zero : expo hE 0 = 0 := by
  ext k; rw [coeff_expo, iter_zero, smul_zero, coeff_zero]

theorem expo_add (a b : A) : expo hE (a + b) = expo hE a + expo hE b := by
  ext k; simp only [coeff_add, coeff_expo, iter_add, smul_add]

theorem expo_of_ker {a : A} (h : E a = 0) : expo hE a = C a := by
  ext k
  rw [coeff_expo, coeff_C]
  rcases k with _ | k
  · simp
  · rw [Function.iterate_succ_apply, h, iter_zero]; simp

theorem derivative_expo (a : A) : derivative (expo hE a) = expo hE (E a) := by
  ext k
  rw [coeff_derivative, coeff_expo, coeff_expo, Function.iterate_succ_apply]
  have : ((k : A) + 1) = algebraMap ℂ A (k + 1) := by simp
  rw [this, mul_comm, ← Algebra.smul_def, smul_smul, Nat.factorial_succ]
  congr 1
  have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have := Nat.factorial_ne_zero k
  push_cast
  field_simp

theorem expo_injective {a : A} (h : expo hE a = 0) : a = 0 := by
  have := coeff_expo hE a 0
  simpa [h] using this.symm

variable [IsDomain A]

theorem expo_mul (a b : A) : expo hE (a * b) = expo hE a * expo hE b := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  obtain ⟨i, hi⟩ := hE a
  obtain ⟨j, hj⟩ := hE b
  obtain ⟨N, hN⟩ : ∃ N, i + j = N := ⟨_, rfl⟩
  induction N generalizing i j a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp only [Function.iterate_zero, id] at hi hj
    simp [hi, hj, expo_zero]
  | succ N ih =>
    rcases i with _ | i
    · rw [show a = 0 from hi, zero_mul, expo_zero, zero_mul]
    rcases j with _ | j
    · rw [show b = 0 from hj, mul_zero, expo_zero, mul_zero]
    have hd : derivative (expo hE (a * b) - expo hE a * expo hE b) = 0 := by
      rw [derivative_sub, derivative_mul]
      simp only [derivative_expo]
      rw [Derivation.leibniz, expo_add, smul_eq_mul, smul_eq_mul,
        ih a (E b) (i + 1) hi j hj (by omega), ih b (E a) (j + 1) hj i hi (by omega)]
      ring
    have hc := eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 hd)
    rw [coeff_sub, mul_coeff_zero] at hc
    simp only [coeff_expo] at hc
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Function.iterate_zero, id, one_smul,
      sub_self, map_zero] at hc
    exact sub_eq_zero.1 hc

/-- The map `expo` as a morphism of algebras. -/
noncomputable def expoHom : A →ₐ[ℂ] A[X] where
  toFun := expo hE
  map_one' := by rw [expo_of_ker hE E.map_one_eq_zero, C_1]
  map_mul' := expo_mul hE
  map_zero' := expo_zero hE
  map_add' := expo_add hE
  commutes' r := expo_of_ker hE (E.map_algebraMap r)

/-- The degree of `a` with respect to `E`. -/
noncomputable def gr (a : A) : ℕ := (expo hE a).natDegree

theorem gr_mul {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) : gr hE (a * b) = gr hE a + gr hE b := by
  rw [gr, expo_mul]
  exact natDegree_mul (fun h => ha (expo_injective hE h)) (fun h => hb (expo_injective hE h))

theorem gr_pow (a : A) (k : ℕ) : gr hE (a ^ k) = k * gr hE a := by
  have h : expo hE (a ^ k) = expo hE a ^ k := map_pow (expoHom hE) a k
  rw [gr, h, natDegree_pow, gr]

theorem gr_aeval (p : ℂ[X]) (a : A) : gr hE (aeval a p) = p.natDegree * gr hE a := by
  have h : expo hE (aeval a p) = aeval (expo hE a) p :=
    (Polynomial.aeval_algHom_apply (expoHom hE) a p).symm
  have h2 : aeval (expo hE a) p = (p.map (algebraMap ℂ A)).comp (expo hE a) := by
    rw [Polynomial.comp, Polynomial.eval₂_map]; rfl
  rw [gr, h, h2, natDegree_comp, natDegree_map, gr]

theorem gr_eq_zero {a : A} : gr hE a = 0 ↔ E a = 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  constructor
  · intro h
    apply expo_injective hE
    rw [← derivative_expo]
    exact derivative_of_natDegree_zero h
  · intro h
    rw [gr, expo_of_ker hE h, natDegree_C]

theorem gr_apply {a : A} (h : E a ≠ 0) : gr hE (E a) + 1 = gr hE a := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  have h0 : gr hE a ≠ 0 := fun h' => h ((gr_eq_zero hE).1 h')
  rw [gr, ← derivative_expo, natDegree_derivative]
  exact Nat.succ_pred_eq_of_ne_zero h0

include hE in
/-- If `a` divides `E a`, then `E a = 0`. -/
theorem eq_zero_of_dvd {a : A} (h : a ∣ E a) : E a = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := h
  have ha : a ≠ 0 := by rintro rfl; simp at h0
  have hb0 : b ≠ 0 := by rintro rfl; exact h0 (by simpa using hb)
  have h1 := gr_apply hE h0
  rw [hb, gr_mul hE ha hb0] at h1
  omega

include hE in
/-- The kernel is factorially closed. -/
theorem ker_of_mul {a b : A} (h : E (a * b) = 0) (h0 : a * b ≠ 0) : E a = 0 ∧ E b = 0 := by
  have := gr_mul hE (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  rw [(gr_eq_zero hE).2 h] at this
  exact ⟨(gr_eq_zero hE).1 (by omega), (gr_eq_zero hE).1 (by omega)⟩

end expo

end DanielewskiSurfaces
