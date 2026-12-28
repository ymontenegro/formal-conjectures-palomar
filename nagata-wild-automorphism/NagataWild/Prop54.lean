/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.SUProperties

/-!
# Propositions 5.3 and 5.4

Propositions 5.3 and 5.4 of Kuroda, arXiv:0801.0117v2, in rank 3.
-/

@[expose] public noncomputable section

open MvPolynomial
namespace NagataWild
open Nagata Brackets
variable {k : Type*} [Field k]

/-- Hypothesis (5.2) together with `f₃^w ∉ k[f₂^w]`. -/
structure H52 (F : Fin 3 → P k) (s : ℕ) (δ : ℝ) : Prop where
  ind : Indep3 F
  odd : Odd s
  s3 : 3 ≤ s
  e0 : gr (F 0) = s * δ
  e1 : gr (F 1) = 2 * δ
  lo : ((s : ℝ) - 2) * δ < gr (F 2)
  hi : gr (F 2) < s * δ
  no : ∀ l : ℕ, gr (F 2) ≠ l * gr (F 1)

/-- (5.5). -/
def H55 (F : Fin 3 → P k) (s : ℕ) (δ : ℝ) : Prop :=
  gr2 (F 0) (F 1) < gr (F 2) - ((s : ℝ) - 2) * δ + min δ (gr3 (F 0) (F 1) (F 2))

namespace H52
variable {F : Fin 3 → P k} {s : ℕ} {δ : ℝ}

lemma δpos (h : H52 F s δ) : 0 < δ := by have := h.ind.gr_pos 1; have := h.e1; linarith
lemma s3' (h : H52 F s δ) : (3 : ℝ) ≤ s := by exact_mod_cast h.s3
lemma δlt (h : H52 F s δ) : δ < gr (F 2) := by
  have := h.lo; have := h.s3'; have := h.δpos; nlinarith

/-- (A1). -/
lemma no' (h : H52 F s δ) (l : ℕ) : gr (F 1) ≠ l * gr (F 2) := by
  intro hl
  have h1 := h.e1; have h2 := h.δlt; have h3 := h.δpos
  rcases Nat.lt_or_ge l 2 with h0 | h0
  · interval_cases l
    · simp at hl; linarith
    · exact h.no 1 (by rw [hl]; push_cast; ring)
  · have : (2 : ℝ) ≤ l := by exact_mod_cast h0
    nlinarith

/-- (A2). -/
lemma semi (h : H52 F s δ) {i j : ℕ} (hij : gr (F 0) = i * gr (F 1) + j * gr (F 2)) :
    s = 3 ∧ gr (F 0) = 2 * gr (F 2) := by
  have hs := h.s3'; have hδ := h.δpos; have hlo := h.lo; have hhi := h.hi; have h2 := h.δlt
  rw [h.e0, h.e1] at hij
  have hj0 : j ≠ 0 := by
    rintro rfl
    have : (s : ℝ) = 2 * i := by
      apply mul_right_cancel₀ hδ.ne'; push_cast at hij; linarith
    have : s = 2 * i := by exact_mod_cast this
    obtain ⟨r, hr⟩ := h.odd
    omega
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have hi0 : i = 0 := by
    by_contra hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    nlinarith
  subst hi0
  have hj2 : j ≠ 1 := by rintro rfl; push_cast at hij; linarith
  have hj3 : j < 3 := by
    by_contra hj3
    have : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    nlinarith
  have hj : j = 2 := by omega
  subst hj
  push_cast at hij
  have : (s : ℝ) < 4 := by
    have : (s : ℝ) * δ < 4 * δ := by linarith
    exact lt_of_mul_lt_mul_right this hδ.le
  have : s < 4 := by exact_mod_cast this
  have := h.s3
  exact ⟨by omega, by rw [h.e0]; linarith⟩
end H52

variable [CharZero k] {F : Fin 3 → P k} {s : ℕ} {δ : ℝ}

/-- Proposition 5.3. -/
theorem prop_5_3 (h : H52 F s δ)
    (h53 : gr2 (F 0) (F 1) ≤ gr (F 2) - ((s : ℝ) - 2) * δ + gr3 (F 0) (F 1) (F 2))
    {q : P k} (hq : q ∈ gen (F 0) (F 2)) (hdrop : gr (F 1 + q) < gr (F 1)) :
    gr (F 0) = 2 * gr (F 2) := by
  have hs := h.s3'; have hδ := h.δpos; have hlo := h.lo; have hhi := h.hi; have h2 := h.δlt
  have e0 := h.e0; have e1 := h.e1
  have hqd := gr_eq_of_drop hdrop
  have hqne : q ≠ 0 := ne_zero_of_gr_pos (by rw [hqd]; exact h.ind.gr_pos 1)
  by_contra hne
  have hlt01 : gr (F 1) < gr (F 0) := by rw [e0, e1]; nlinarith
  have hc : ¬ Formal (F 2) (F 0) q := not_formal_of_ne hqne fun a b hab => by
    rw [hqd] at hab
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact h.no' a (by rw [hab]; push_cast; ring)
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have : (0 : ℝ) ≤ a * gr (F 2) := by have := gr_nonneg (F 2); positivity
      nlinarith
  have hq' : q ∈ gen (F 2) (F 0) := by rwa [gen_symm]
  have hno : ∀ l : ℕ, gr (F 0) ≠ l * gr (F 2) := fun l hl =>
    hne (h.semi (i := 0) (j := l) (by rw [hl]; push_cast; ring)).2
  obtain ⟨r, hr, hr3, her, -⟩ := lemma_3_3_ii h.ind.i20 hq' hc (by linarith) (by linarith) hno
  have hc' : ¬ Formal (F 0) (F 2) q := not_formal_of_ne hqne fun a b hab => by
    rw [hqd] at hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact h.no' b (by rw [hab]; push_cast; ring)
    · have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have : (0 : ℝ) ≤ b * gr (F 2) := by have := gr_nonneg (F 2); positivity
      nlinarith
  obtain ⟨p, m, hp, hm, -, hpm, -, hii⟩ := lemma_3_2 h.ind.i20.symm hq hc'
  have hpr : m * r = 2 * p := by
    have h3 : (m * r : ℝ) * gr (F 2) = (2 * p : ℝ) * gr (F 2) := by
      linear_combination -2 * hpm - (m : ℝ) * her
    exact_mod_cast mul_right_cancel₀ (h.ind.gr_pos 2).ne' h3
  have hm2 : (2 : ℝ) ≤ m := by
    have : m ≠ 1 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hr; omega
    exact_mod_cast (show 2 ≤ m by omega)
  have ht : triple (F 0) (F 2) (F 1) ≠ 0 := by
    have : triple (F 0) (F 2) (F 1) = -triple (F 0) (F 1) (F 2) := by
      simp only [triple, bracket]; ring
    rw [this]; exact neg_ne_zero.mpr h.ind
  have hf := hii (F 1) ht hdrop
  have h3 : gr3 (F 0) (F 2) (F 1) = gr3 (F 0) (F 1) (F 2) := by
    rw [gr3_cyclic (F 0) (F 1) (F 2), gr3_swap, ]
  rw [h3] at hf
  have hr3' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have h4 : 3 * gr (F 2) ≤ 2 * (s * δ) := by
    rw [← e0, her]; exact mul_le_mul_of_nonneg_right hr3' (gr_nonneg _)
  have h5 : 2 * (s * δ) ≤ m * gr (F 0) := by
    rw [← e0]; exact mul_le_mul_of_nonneg_right hm2 (gr_nonneg _)
  have h6 : 3 * δ ≤ s * δ := by nlinarith
  linarith

omit [CharZero k] in
lemma triple021 (f g h : P k) (H : triple f g h ≠ 0) : triple f h g ≠ 0 := by
  have : triple f h g = -triple f g h := by simp only [triple, bracket]; ring
  rw [this]; exact neg_ne_zero.mpr H

omit [CharZero k] in
lemma gr3_021 (f g h : P k) : gr3 f h g = gr3 f g h := by
  rw [gr3, gr3, show triple f h g = -triple f g h by simp only [triple, bracket]; ring, gr_neg]

/-- The arithmetic of (5.6). -/
lemma arithmetic_5_6 {p q s : ℕ} {δ d : ℝ} (hδ : 0 < δ) (hs : Odd s) (hs3 : 3 ≤ s)
    (hcop : p.Coprime q) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpd : (p : ℝ) * d = q * (2 * δ))
    (hlo : ((s : ℝ) - 2) * δ < d) (hhi : d < s * δ)
    (h56 : q * (2 * δ) - 2 * d + ((s : ℝ) - 2) * δ < s * δ) :
    s = 3 ∧ 3 * d = 4 * δ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- `q δ < d + δ`
  have hA : q * δ < d + δ := by linarith
  have hd0 : 0 < d := by have : (3 : ℝ) ≤ s := by exact_mod_cast hs3
                         nlinarith
  have hp4 : p < 4 := by
    by_contra hh
    have : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    have h1 : 4 * d ≤ q * (2 * δ) := by rw [← hpd]; exact mul_le_mul_of_nonneg_right this hd0.le
    have h2 : 2 * δ ≤ q * δ := mul_le_mul_of_nonneg_right hq' hδ.le
    linarith
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hd : d = q * δ := by push_cast at hpd; linarith
    rw [hd] at hlo hhi
    have h1 : (s : ℝ) - 2 < q := lt_of_mul_lt_mul_right hlo hδ.le
    have h2 : (q : ℝ) < s := lt_of_mul_lt_mul_right hhi hδ.le
    have h1' : s < q + 2 := by
      have : (s : ℝ) < q + 2 := by linarith
      exact_mod_cast this
    have h2' : q < s := by exact_mod_cast h2
    obtain ⟨r, hr⟩ := hs
    have h3 : q = 2 * r := by omega
    rw [h3] at hcop
    simp [Nat.coprime_mul_iff_right] at hcop
  have hp3 : p = 3 := by omega
  subst hp3
  push_cast at hpd
  have hq3 : q < 3 := by
    by_contra hh
    have : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    have : 3 * δ ≤ q * δ := mul_le_mul_of_nonneg_right this hδ.le
    linarith
  have hq2 : q = 2 := by omega
  subst hq2
  push_cast at hpd
  refine ⟨?_, by linarith⟩
  have : (s : ℝ) < 4 := by
    have : (s : ℝ) * δ < 4 * δ := by linarith
    exact lt_of_mul_lt_mul_right this hδ.le
  have : s < 4 := by exact_mod_cast this
  omega

/-- Case A of 5.4: there is cancellation in `φ₁`. This is (5.7). -/
theorem case_A (h : H52 F s δ) (h55 : H55 F s δ) {q : P k} (hq : q ∈ gen (F 1) (F 2))
    (hdrop : gr (F 0 + q) < gr (F 0)) (hc : ¬ Formal (F 1) (F 2) q) :
    s = 3 ∧ 3 * gr (F 2) = 4 * δ ∧ 7 * δ < 3 * gr (F 0 + q) := by
  obtain ⟨p, m, hp, hm, hcop, hpm, -, hii⟩ := lemma_3_2 h.ind.i12 hq hc
  have ht : triple (F 1) (F 2) (F 0) ≠ 0 := by
    rw [triple_cyclic]; exact h.ind
  have hf := hii (F 0) ht hdrop
  have h3 : gr3 (F 1) (F 2) (F 0) = gr3 (F 0) (F 1) (F 2) := gr3_cyclic _ _ _
  rw [h3, gr2_symm (F 0) (F 1), h.e1] at hf
  rw [h.e1] at hpm
  have hmin := min_le_right δ (gr3 (F 0) (F 1) (F 2))
  have h55' := h55
  unfold H55 at h55'
  have e0 := h.e0
  have hp2 : 2 ≤ p := by
    have : p ≠ 1 := by
      rintro rfl
      exact h.no m (by rw [h.e1]; push_cast at hpm; linarith)
    omega
  have hm2 : 2 ≤ m := by
    have : m ≠ 1 := by
      rintro rfl
      exact h.no' p (by rw [h.e1]; push_cast at hpm; linarith)
    omega
  obtain ⟨hs, hd⟩ := arithmetic_5_6 h.δpos h.odd h.s3 hcop hp2 hm2 hpm h.lo h.hi (by linarith)
  refine ⟨hs, hd, ?_⟩
  subst hs
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have := mul_le_mul_of_nonneg_right hm2' h.δpos.le
  push_cast at *
  linarith

/-- Case B of 5.4: there is no cancellation in `φ₁`. These are (5.8)–(5.11). -/
theorem case_B (h : H52 F s δ) (h55 : H55 F s δ) {q : P k}
    (hdrop : gr (F 0 + q) < gr (F 0)) (hF : Formal (F 1) (F 2) q) :
    s = 3 ∧ 2 * gr (F 2) = 3 * δ ∧ δ < gr (F 0 + q) ∧
      gr2 (F 0 + q) (F 2) = δ + gr2 (F 1) (F 2) ∧
      gr2 (F 0 + q) (F 1) = gr (F 2) + gr2 (F 1) (F 2) := by
  have hqd := gr_eq_of_drop hdrop
  have hqne : q ≠ 0 := ne_zero_of_gr_pos (by rw [hqd]; exact h.ind.gr_pos 0)
  obtain ⟨i, j, hij⟩ := hF.exists_eq_symm hqne
  obtain ⟨hs, h02⟩ := h.semi (hqd ▸ hij)
  have hδ := h.δpos
  have hd2 : 2 * gr (F 2) = 3 * δ := by rw [← h02, h.e0, hs]; norm_num
  have e0 : gr (F 0) = 3 * δ := by rw [h02, hd2]
  have e1 := h.e1
  obtain ⟨a, c, ψ, hψ, hψg, he, -⟩ := lemma_4_1_i h.odd h.s3 hδ e1 h.lo hF (by rw [hqd, h.e0])
  have hs' : (s : ℝ) = 3 := by exact_mod_cast hs
  rw [hs'] at hψg
  obtain ⟨e, e', rfl⟩ := linear_of_mem (h.ind.gr_pos 1) hψ (by rw [e1]; linarith)
  have ha : a ≠ 0 := by
    rintro rfl
    have : gr q < 3 * δ := by
      rw [he]
      simp only [map_zero, zero_mul, zero_add]
      exact gr_add_lt_of ((gr_C_mul_le _ _).trans_lt (by linarith)) (hψg.trans_lt (by linarith))
    linarith
  have h55' := h55
  unfold H55 at h55'
  rw [hs'] at h55'
  have hm1 := min_le_left δ (gr3 (F 0) (F 1) (F 2))
  have hm2 := min_le_right δ (gr3 (F 0) (F 1) (F 2))
  have hγ01 : gr2 (F 0) (F 1) < gr (F 2) := by linarith
  have hγ12 : 0 < gr2 (F 1) (F 2) := gr2_pos h.ind.i12
  -- (5.8)
  have k1 := lemma_3_4 h.ind.i01 h.ind.i20.symm h.ind.i12
  have k2 := lemma_3_4 h.ind.i01.symm h.ind.i12 h.ind.i20.symm
  rw [gr2_symm (F 0) (F 1)] at k2
  have h58 : gr2 (F 0) (F 2) = δ + gr2 (F 1) (F 2) := by
    rcases le_max_iff.mp k1 with h1 | h1
    · rcases le_max_iff.mp k2 with h2 | h2 <;> linarith
    · linarith
  have E : F 0 + q = F 0 + C a * F 2 ^ 2 + C c * F 2 + C e * F 1 + C e' := by rw [he]; ring
  set B := bracket (F 1) (F 2) with hB
  have hBg : grB B = gr2 (F 1) (F 2) := rfl
  have hcB (x : k) : grB ((C x : P k) • B) ≤ gr2 (F 1) (F 2) :=
    (grB_smul_le _ _).trans (by rw [hBg, gr_C, zero_add])
  refine ⟨hs, hd2, ?_, ?_, ?_⟩
  · -- (5.11)
    have := quadratic_bound (c := c) (e := e) (e' := e') ha (h.ind.gr_pos 2) h.ind
    rw [E]; linarith
  · -- (5.9)
    have e2 : bracket (F 0 + q) (F 2) = bracket (F 0) (F 2) + (C e : P k) • B := by
      rw [E]
      simp only [br_add_left, br_C_mul_left, br_sq_left, br_self, br_C_left, smul_zero, add_zero]
      rfl
    rw [gr2_eq, e2, grB_add_left, ← gr2_eq, h58]
    refine (hcB e).trans_lt ?_
    rw [← gr2_eq, h58]; linarith
  · -- (5.10)
    have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
    have e2 : bracket (F 0 + q) (F 1) =
        -((C (2 * a) * F 2) • B) + (bracket (F 0) (F 1) + -((C c : P k) • B)) := by
      rw [E]
      simp only [br_add_left, br_C_mul_left, br_sq_left, br_self, br_C_left, smul_zero, add_zero,
        br_swap (F 2) (F 1), smul_neg, smul_smul]
      rw [show (C a * (2 * F 2) : P k) = C (2 * a) * F 2 by rw [map_mul, map_ofNat]; ring, ← hB]
      abel
    have htop : grB (-((C (2 * a) * F 2) • B)) = gr (F 2) + gr2 (F 1) (F 2) := by
      rw [grB_neg, grB_smul (mul_ne_zero (by simpa using h2a) (h.ind.ne_zero 2))
        (indep2_iff.mp h.ind.i12), gr_C_mul h2a, hBg]
    rw [gr2_eq, e2, grB_add_left, htop]
    rw [htop]
    refine (grB_add_le _ _).trans_lt (max_lt (by rw [← gr2_eq]; linarith) ?_)
    rw [grB_neg]
    exact (hcB c).trans_lt (by linarith)

omit [CharZero k] in
/-- An elementary reduction at `i` needs an element of `others F i` of the same degree as `F i`. -/
lemma not_admitsElem {F : Fin 3 → P k}
    (h : ∀ i, ∀ φ ∈ others F i, gr (F i + φ) < gr (F i) → False) : ¬ AdmitsElem F := by
  rintro ⟨i, G, q, hq, rfl, hd⟩
  exact h i q hq (by simpa using hd)

/-- Proposition 5.4 in rank 3. Hypothesis `N` says `(f₁')^w ∉ k[S₁]^w`. -/
theorem prop_5_4 (h : H52 F s δ) (h55 : H55 F s δ) {q : P k} (hq : q ∈ others F 0)
    (hdrop : gr (F 0 + q) < gr (F 0)) :
    (gr (F 0) = 2 * gr (F 2) ∨
      (2 * gr (F 1) = 3 * gr (F 2) ∧ ¬ AdmitsQSU (Function.update F 0 (F 0 + q)))) ∧
    ((∀ φ ∈ others F 0, φ ≠ 0 → gr φ ≠ gr (F 0 + q)) →
      ¬ AdmitsElem (Function.update F 0 (F 0 + q)) ∧
      (gr (F 0) = 2 * gr (F 2) → ∀ (σ : Equiv.Perm (Fin 3)) (G : Fin 3 → P k),
        QuasiSU (Function.update F 0 (F 0 + q) ∘ σ) G → σ = 1 ∧ QuasiSU F G)) := by
  have hind : Indep3 (Function.update F 0 (F 0 + q)) := h.ind.update hq
  have hq' := hq
  rw [others_0] at hq'
  set F' := Function.update F 0 (F 0 + q) with hF'
  have f0 : F' 0 = F 0 + q := by simp [hF']
  have f1 : F' 1 = F 1 := by simp [hF']
  have f2 : F' 2 = F 2 := by simp [hF']
  have hδ := h.δpos
  have e0 := h.e0
  have e1 := h.e1
  -- `N`, in terms of degrees
  have N1 (hN : ∀ φ ∈ others F 0, φ ≠ 0 → gr φ ≠ gr (F 0 + q)) (l : ℕ) :
      gr (F' 0) ≠ l * gr (F' 1) := fun hl => by
    rw [f0, f1] at hl
    refine hN (F 1 ^ l) ?_ (pow_ne_zero _ (h.ind.ne_zero 1)) (by rw [gr_pow, hl])
    rw [others_0]; exact pow_mem (left_mem_gen _ _) _
  have N2 (hN : ∀ φ ∈ others F 0, φ ≠ 0 → gr φ ≠ gr (F 0 + q)) (l : ℕ) :
      gr (F' 0) ≠ l * gr (F' 2) := fun hl => by
    rw [f0, f2] at hl
    refine hN (F 2 ^ l) ?_ (pow_ne_zero _ (h.ind.ne_zero 2)) (by rw [gr_pow, hl])
    rw [others_0]; exact pow_mem (right_mem_gen _ _) _
  have case0 (hN : ∀ φ ∈ others F 0, φ ≠ 0 → gr φ ≠ gr (F 0 + q)) :
      ∀ φ ∈ others F' 0, gr (F' 0 + φ) < gr (F' 0) → False := fun φ hφ hd => by
    have hg := gr_eq_of_drop hd
    refine hN φ ?_ (ne_zero_of_gr_pos (by rw [hg]; exact hind.gr_pos 0)) (by rw [hg, f0])
    rw [others_0, f1, f2] at hφ; rwa [others_0]
  by_cases hF : Formal (F 1) (F 2) q
  · -- case B
    obtain ⟨hs, hd2, h511, h59, h510⟩ := case_B h h55 hdrop hF
    have hs' : (s : ℝ) = 3 := by exact_mod_cast hs
    rw [hs'] at e0
    have h02 : gr (F 0) = 2 * gr (F 2) := by linarith
    refine ⟨Or.inl h02, fun hN => ?_⟩
    have n1 := N1 hN
    have n2 := N2 hN
    rw [← f0] at h511
    have h59' : gr2 (F' 0) (F' 2) = δ + gr2 (F' 1) (F' 2) := by rw [f0, f1, f2]; exact h59
    have h510' : gr2 (F' 0) (F' 1) = gr (F' 2) + gr2 (F' 1) (F' 2) := by
      rw [f0, f1, f2]; exact h510
    have e1' : gr (F' 1) = 2 * δ := by rw [f1, e1]
    have d2 : 2 * gr (F' 2) = 3 * δ := by rw [f2, hd2]
    have hγ : 0 < gr2 (F' 1) (F' 2) := gr2_pos hind.i12
    have hε : 0 < gr3 (F' 0) (F' 1) (F' 2) := gr3_pos hind
    -- (ii)
    have hii : ∀ a b : ℕ, gr (F' 1) ≠ a * gr (F' 0) + b * gr (F' 2) := fun a b hab => by
      have hb0 : (0 : ℝ) ≤ b * gr (F' 2) := by have := gr_nonneg (F' 2); positivity
      rcases Nat.lt_or_ge a 2 with ha | ha
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · interval_cases a
          · simp at hab; linarith
          · exact n1 1 (by rw [hab]; push_cast; ring)
        · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
          interval_cases a
          · rcases Nat.lt_or_ge b 2 with hb' | hb'
            · interval_cases b
              push_cast at hab; linarith
            · have : (2 : ℝ) ≤ b := by exact_mod_cast hb'
              nlinarith
          · have := mul_le_mul_of_nonneg_right hb1 (gr_nonneg (F' 2))
            push_cast at hab
            linarith
      · have : (2 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
    -- (iii)
    have hiii : ∀ a b : ℕ, gr (F' 2) ≠ a * gr (F' 0) + b * gr (F' 1) := fun a b hab => by
      have ha0 : (0 : ℝ) ≤ a * gr (F' 0) := by have := gr_nonneg (F' 0); positivity
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rcases Nat.lt_or_ge a 2 with ha | ha
        · interval_cases a
          · simp at hab; linarith
          · exact n2 1 (by rw [hab]; push_cast; ring)
        · have : (2 : ℝ) ≤ a := by exact_mod_cast ha
          simp at hab
          nlinarith
      · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        nlinarith
    constructor
    · refine not_admitsElem fun i => ?_
      fin_cases i
      · exact case0 hN
      · -- `i = 2` in the paper
        intro φ hφ hd
        simp only [Fin.mk_one] at hφ hd
        rw [others_1] at hφ
        have hg := gr_eq_of_drop hd
        have hφ0 : φ ≠ 0 := ne_zero_of_gr_pos (by rw [hg]; exact hind.gr_pos 1)
        have hc : ¬ Formal (F' 2) (F' 0) φ := not_formal_of_ne hφ0 fun a b hab =>
          hii b a (by rw [← hg, hab]; ring)
        obtain ⟨p, m, hp, hm, hcop, hpm, hi, hf⟩ :=
          lemma_3_2 hind.i20 (by rwa [gen_symm]) hc
        have hf := hf (F' 1) (by rw [← triple_cyclic]; exact hind) hd
        rw [show gr3 (F' 2) (F' 0) (F' 1) = gr3 (F' 0) (F' 1) (F' 2) by
          rw [gr3_cyclic (F' 0) (F' 1) (F' 2)], gr2_symm (F' 1) (F' 2)] at hf
        rw [gr2_symm (F' 0) (F' 2), h59', hg] at hi
        -- `p gr F'₀ = m gr F'₂`
        have hp2 : 2 ≤ p := by
          have : p ≠ 1 := by rintro rfl; exact n2 m (by push_cast at hpm; linarith)
          omega
        have hm2 : 2 ≤ m := by
          have : m ≠ 1 := by
            rintro rfl
            exact hiii p 0 (by push_cast at hpm ⊢; linarith)
          omega
        have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        -- `m gr F'₂ < 5δ/2 + gr F'₀`
        have hb1 : m * gr (F' 2) + gr2 (F' 1) (F' 2) ≤ δ + gr (F' 2) + gr (F' 0) := by linarith
        have hm3 : m < 4 := by
          by_contra hh
          have h4 : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
          have h5 : 2 * gr (F' 0) ≤ m * gr (F' 2) := by
            rw [← hpm]; exact mul_le_mul_of_nonneg_right hp2' (gr_nonneg _)
          have h6 : 4 * gr (F' 2) ≤ m * gr (F' 2) :=
            mul_le_mul_of_nonneg_right h4 (gr_nonneg _)
          linarith
        have hp3 : p < 4 := by
          by_contra hh
          have h4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
          have h5 : 4 * gr (F' 0) ≤ m * gr (F' 2) := by
            rw [← hpm]; exact mul_le_mul_of_nonneg_right h4 (gr_nonneg _)
          have h6 : 2 * gr (F' 2) ≤ m * gr (F' 2) :=
            mul_le_mul_of_nonneg_right hm2' (gr_nonneg _)
          linarith
        interval_cases p <;> interval_cases m
        · simp at hcop
        · push_cast at *; linarith
        · push_cast at *; linarith
        · simp at hcop
      · -- `i = 3` in the paper
        intro φ hφ hd
        simp only [Fin.reduceFinMk] at hφ hd
        rw [others_2] at hφ
        have hg := gr_eq_of_drop hd
        have hφ0 : φ ≠ 0 := ne_zero_of_gr_pos (by rw [hg]; exact hind.gr_pos 2)
        have := lemma_3_3_i hind.i01 hφ (not_formal_of_ne hφ0 fun a b => by rw [hg]; exact hiii a b)
          n1 (fun l hl => hii l 0 (by rw [hl]; push_cast; ring))
        rw [h510', hg] at this
        linarith
    · intro _ σ G hG
      rcases p51_iv hG (by rw [h59']; linarith) (by rw [h59', h510']; linarith) with ⟨hσ, hg⟩ | ⟨r,
          hr, hr'⟩
      · subst hσ
        refine ⟨rfl, ?_⟩
        have hG' : QuasiSU F' G := by simpa using hG
        have hG0 : gr (G 0) = gr (F 0) := by rw [e1'] at hg; linarith
        refine ⟨h.ind, hG'.indG, ?_, ?_, hG'.su1c |> fun x => by rwa [f2] at x, hG0.ge, ?_,
          hG'.su3a, hG'.su3b, ?_, ?_, ?_, hG'.su6⟩
        · have h1 := hG'.su1a
          rw [f0, f1, f2] at h1
          have : G 0 - F 0 = (G 0 - (F 0 + q)) + q := by ring
          rw [this]; exact add_mem h1 hq'
        · have h1 := hG'.su1b; rwa [f1, f2] at h1
        · have h1 := hG'.su2b; rwa [f1] at h1
        · have h1 := hG'.su4a; rwa [f2] at h1
        · have h1 := hG'.su4b; rwa [f2] at h1
        · have h1 := hG'.su5; rwa [f2] at h1
      · exfalso
        rw [e1'] at hr'
        have h8 : (3 * r : ℝ) = 8 := by
          apply mul_right_cancel₀ hδ.ne'
          linear_combination -(r : ℝ) * d2 - 2 * hr'
        have : 3 * r = 8 := by exact_mod_cast h8
        omega
  · -- case A
    obtain ⟨hs, hd2, h57⟩ := case_A h h55 hq' hdrop hF
    have hs' : (s : ℝ) = 3 := by exact_mod_cast hs
    rw [hs'] at e0
    have e1' : gr (F' 1) = 2 * δ := by rw [f1, e1]
    have d2 : 3 * gr (F' 2) = 4 * δ := by rw [f2, hd2]
    have hlo : 7 * δ < 3 * gr (F' 0) := by rw [f0]; exact h57
    have hhi : gr (F' 0) < 3 * δ := by rw [f0, ← e0]; exact hdrop
    -- `2 gr f₁'` is not an odd multiple `≥ 3` of `gr f₃`
    have hodd : ∀ r : ℕ, Odd r → 2 * gr (F' 0) ≠ r * gr (F' 2) := fun r hr hh => by
      have h1 : (r : ℝ) < 5 := by
        by_contra h5
        have := mul_le_mul_of_nonneg_right (not_lt.mp h5) (gr_nonneg (F' 2))
        linarith
      have h2 : (3 : ℝ) < r := by
        by_contra h5
        have := mul_le_mul_of_nonneg_right (not_lt.mp h5) (gr_nonneg (F' 2))
        linarith
      have h1' : r < 5 := by exact_mod_cast h1
      have h2' : 3 < r := by exact_mod_cast h2
      obtain ⟨t, ht⟩ := hr
      omega
    refine ⟨Or.inr ⟨by linarith, ?_⟩, fun hN => ⟨?_, fun h02 => by linarith⟩⟩
    · rintro ⟨σ, G, hG⟩
      rcases p51_iii hG (by linarith) (by linarith) (by linarith) with h1 | ⟨r, hr, -, h1⟩
      · linarith
      · exact hodd r hr h1
    · have n1 := N1 hN
      have n2 := N2 hN
      refine not_admitsElem fun i => ?_
      fin_cases i
      · exact case0 hN
      · intro φ hφ hd
        simp only [Fin.mk_one] at hφ hd
        rw [others_1, gen_symm] at hφ
        have hg := gr_eq_of_drop hd
        have hφ0 : φ ≠ 0 := ne_zero_of_gr_pos (by rw [hg]; exact hind.gr_pos 1)
        obtain ⟨r, hr, -, h1, -⟩ := lemma_3_3_ii hind.i20 hφ
          (not_formal_of_ne hφ0 fun a b hab => by
            rw [hg] at hab
            rcases Nat.eq_zero_or_pos b with rfl | hb
            · exact h.no' a (by rw [← f1, ← f2, hab]; push_cast; ring)
            · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
              have : (0 : ℝ) ≤ a * gr (F' 2) := by have := gr_nonneg (F' 2); positivity
              nlinarith)
          (by linarith) (by linarith) n2
        exact hodd r hr h1
      · intro φ hφ hd
        simp only [Fin.reduceFinMk] at hφ hd
        rw [others_2, gen_symm] at hφ
        have hg := gr_eq_of_drop hd
        have hφ0 : φ ≠ 0 := ne_zero_of_gr_pos (by rw [hg]; exact hind.gr_pos 2)
        obtain ⟨r, -, hr3, h1, -⟩ := lemma_3_3_ii hind.i01.symm hφ
          (not_formal_of_ne hφ0 fun a b hab => by
            rw [hg] at hab
            rcases Nat.eq_zero_or_pos b with rfl | hb
            · exact h.no a (by rw [← f1, ← f2, hab]; push_cast; ring)
            · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
              have : (0 : ℝ) ≤ a * gr (F' 1) := by have := gr_nonneg (F' 1); positivity
              nlinarith)
          (by linarith) (by linarith) n1
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        have := mul_le_mul_of_nonneg_right this (gr_nonneg (F' 1))
        linarith

end NagataWild
