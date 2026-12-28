/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.Basic

/-!
# Degrees of 2-forms

Basic lemmas on `gr` and `gr2` used in the normal forms and in Proposition 5.4.
-/

@[expose] public noncomputable section

open MvPolynomial
namespace NagataWild
namespace Brackets
open Nagata
variable {k : Type*} [Field k]

lemma gr_add_le_of {f g : P k} {d : ℝ} (hf : gr f ≤ d) (hg : gr g ≤ d) : gr (f + g) ≤ d :=
  (gr_add_le f g).trans (max_le hf hg)
lemma gr_add_lt_of {f g : P k} {d : ℝ} (hf : gr f < d) (hg : gr g < d) : gr (f + g) < d :=
  (gr_add_le f g).trans_lt (max_lt hf hg)
lemma gr_sub_le_of {f g : P k} {d : ℝ} (hf : gr f ≤ d) (hg : gr g ≤ d) : gr (f - g) ≤ d :=
  (gr_sub_le f g).trans (max_le hf hg)

/-! ### 2-forms -/

/-- The degree of a 2-form given by its coefficients. -/
def grB (v : Fin 3 → Fin 3 → P k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin 3 × Fin 3 => gr (v ij.1 ij.2))

lemma gr2_eq (f g : P k) : gr2 f g = grB (bracket f g) := rfl

lemma le_grB (v : Fin 3 → Fin 3 → P k) (i j : Fin 3) : gr (v i j) ≤ grB v :=
  Finset.le_sup' (fun ij : Fin 3 × Fin 3 => gr (v ij.1 ij.2)) (Finset.mem_univ (i, j))

lemma grB_le {v : Fin 3 → Fin 3 → P k} {d : ℝ} (h : ∀ i j, gr (v i j) ≤ d) : grB v ≤ d :=
  Finset.sup'_le _ _ fun ij _ => h ij.1 ij.2

lemma exists_grB (v : Fin 3 → Fin 3 → P k) : ∃ i j, grB v = gr (v i j) := by
  obtain ⟨ij, -, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin 3 × Fin 3))
    (fun ij : Fin 3 × Fin 3 => gr (v ij.1 ij.2))
  exact ⟨ij.1, ij.2, h⟩

lemma grB_nonneg (v : Fin 3 → Fin 3 → P k) : 0 ≤ grB v := (gr_nonneg _).trans (le_grB v 0 0)
@[simp] lemma grB_zero : grB (0 : Fin 3 → Fin 3 → P k) = 0 :=
  le_antisymm (grB_le fun _ _ => by simp) (grB_nonneg _)

@[simp] lemma grB_neg (v : Fin 3 → Fin 3 → P k) : grB (-v) = grB v := by simp [grB]

lemma grB_add_le (v w : Fin 3 → Fin 3 → P k) : grB (v + w) ≤ max (grB v) (grB w) :=
  grB_le fun i j => (gr_add_le _ _).trans (max_le_max (le_grB v i j) (le_grB w i j))

lemma grB_add_left {v w : Fin 3 → Fin 3 → P k} (h : grB w < grB v) : grB (v + w) = grB v := by
  apply le_antisymm ((grB_add_le v w).trans (max_le le_rfl h.le))
  obtain ⟨i, j, hij⟩ := exists_grB v
  rw [hij, ← gr_add_of_lt ((le_grB w i j).trans_lt (h.trans_eq hij))]
  exact le_grB (v + w) i j

lemma grB_add_right {v w : Fin 3 → Fin 3 → P k} (h : grB v < grB w) : grB (v + w) = grB w := by
  rw [add_comm, grB_add_left h]

lemma grB_smul_le (p : P k) (v : Fin 3 → Fin 3 → P k) : grB (p • v) ≤ gr p + grB v :=
  grB_le fun i j => (gr_mul_le _ _).trans (by simpa using le_grB v i j)

lemma grB_smul {p : P k} {v : Fin 3 → Fin 3 → P k} (hp : p ≠ 0) (hv : v ≠ 0) :
    grB (p • v) = gr p + grB v := by
  apply le_antisymm (grB_smul_le p v)
  have hcoord : ∀ i j, v i j ≠ 0 → gr p + gr (v i j) ≤ grB (p • v) := fun i j h => by
    rw [← gr_mul hp h]; exact le_grB (p • v) i j
  obtain ⟨i, j, hij⟩ := exists_grB v
  by_cases h : v i j = 0
  · have hv0 : grB v = 0 := by rw [hij, h, gr_zero]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
    have := hcoord a b hb
    linarith [gr_nonneg (v a b)]
  · rw [hij]; exact hcoord i j h

/-! ### Brackets -/

lemma euler_sub (i : Fin 3) (f g : P k) : euler i (f - g) = euler i f - euler i g := by
  simp [euler, mul_sub]
lemma indep2_iff {f g : P k} : Indep2 f g ↔ bracket f g ≠ 0 := by
  constructor
  · rintro ⟨i, j, h⟩ h0; exact h (by rw [h0]; rfl)
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    exact ⟨i, j, hj⟩

lemma br_add_left (f g h : P k) : bracket (f + g) h = bracket f h + bracket g h := by
  funext i j; simp only [bracket, euler_add, Pi.add_apply]; ring
lemma br_sub_left (f g h : P k) : bracket (f - g) h = bracket f h - bracket g h := by
  funext i j; simp only [bracket, euler_sub, Pi.sub_apply]; ring
lemma br_mul_left (f g h : P k) : bracket (f * g) h = g • bracket f h + f • bracket g h := by
  funext i j
  simp only [bracket, euler_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
@[simp] lemma br_C_left (c : k) (h : P k) : bracket (C c) h = 0 := by
  funext i j; simp [bracket]
lemma br_C_mul_left (c : k) (g h : P k) : bracket (C c * g) h = (C c : P k) • bracket g h := by
  rw [br_mul_left, br_C_left, smul_zero, zero_add]
lemma br_swap (f g : P k) : bracket f g = -bracket g f := by
  funext i j; simp only [bracket, Pi.neg_apply]; ring
@[simp] lemma br_self (f : P k) : bracket f f = 0 := by
  funext i j; simp only [bracket, Pi.zero_apply]; ring
lemma br_sq_left (g h : P k) : bracket (g ^ 2) h = (2 * g) • bracket g h := by
  rw [pow_two, br_mul_left, ← add_smul, two_mul]

/-- `d(p(h)) ∧ dg = p'(h) dh ∧ dg`. -/
lemma br_aeval_left (p : Polynomial k) (h g : P k) :
    bracket (Polynomial.aeval h p) g = Polynomial.aeval h (Polynomial.derivative p) • bracket h g :=
        by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, br_add_left, hp, hq, add_smul]
  | monomial n a =>
    induction n with
    | zero => simp [algebraMap_eq]
    | succ n ih =>
      rw [show Polynomial.monomial (n + 1) a = Polynomial.monomial n a * Polynomial.X by
        rw [Polynomial.monomial_mul_X]]
      rw [map_mul, Polynomial.aeval_X, br_mul_left, ih, smul_smul, ← add_smul]
      congr 1
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul,
        Polynomial.aeval_X]
      ring

lemma br_adjoin_self {h p : P k} (hp : p ∈ Algebra.adjoin k {h}) : bracket p h = 0 := by
  obtain ⟨q, rfl⟩ := mem_adjoin1.mp hp
  rw [br_aeval_left, br_self, smul_zero]

/-! ### Triples -/

lemma triple_eq (f g h : P k) : triple f g h =
    euler 0 h * bracket f g 1 2 - euler 1 h * bracket f g 0 2 + euler 2 h * bracket f g 0 1 := by
  simp only [triple, bracket]; ring

lemma gr3_pos {f g h : P k} (H : triple f g h ≠ 0) : 0 < gr3 f g h := by
  refine lt_of_le_of_ne (gr_nonneg _) fun h0 => ?_
  obtain ⟨c, hc⟩ := gr_eq_zero_iff.mp h0.symm
  have hz : constantCoeff (triple f g h) = 0 := by simp [triple, euler]
  rw [hc] at hz H
  simp at hz
  exact H (by simp [hz])

/-- If `df ∧ dh` is a multiple of `dg ∧ dh`, then `df ∧ dg ∧ dh = 0`. -/
lemma triple_zero_of_smul {f g h p : P k} (e : bracket f h = p • bracket g h) : triple f g h = 0 :=
    by
  have h1 : triple f g h = -(euler 0 g * bracket f h 1 2 - euler 1 g * bracket f h 0 2 +
      euler 2 g * bracket f h 0 1) := by simp only [triple, bracket]; ring
  rw [h1, e]
  simp only [Pi.smul_apply, smul_eq_mul, bracket]; ring

end Brackets
end NagataWild
