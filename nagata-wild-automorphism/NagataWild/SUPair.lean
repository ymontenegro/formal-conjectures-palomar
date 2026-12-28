/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.NormalForms

/-!
# The structure of a quasi Shestakov–Umirbaev pair

Properties P1–P5, P11 and P12 of Kuroda, arXiv:0801.0117v2, §4, gathered in one normal form.
-/

@[expose] public noncomputable section

open MvPolynomial
namespace NagataWild
open Nagata Brackets
variable {k : Type*} [Field k]

/-- The content of P1–P5, P11 and P12 for a quasi Shestakov–Umirbaev pair. -/
structure SUForm (F G : Fin 3 → P k) (s : ℕ) (δ : ℝ) (a b c d : k) (ψ : P k) : Prop where
  odd : Odd s
  s3 : 3 ≤ s
  δpos : 0 < δ
  e0 : gr (G 0) = s * δ
  e1 : gr (G 1) = 2 * δ
  d1 : gr (F 1) = 2 * δ
  g1 : G 1 = F 1 + C b * F 2 + C d
  g0 : G 0 = F 0 + C a * F 2 ^ 2 + C c * F 2 + ψ
  ψmem : ψ ∈ Algebra.adjoin k {F 1}
  ψgr : gr ψ ≤ ((s : ℝ) - 1) * δ
  d2 : ((s : ℝ) - 2) * δ + gr2 (G 0) (G 1) ≤ gr (F 2)
  d2lt : gr (F 2) < s * δ
  ηpos : 0 < gr2 (G 0) (G 1)
  ha : a ≠ 0 → s = 3 ∧ 2 * gr (F 2) ≤ 3 * δ
  hb : b ≠ 0 → s = 3 ∧ gr (F 2) < 2 * δ
  γ12 : s * δ + gr2 (G 0) (G 1) ≤ gr2 (F 1) (F 2)
  γ02 : gr2 (F 0) (F 2) = ((s : ℝ) - 2) * δ + gr2 (F 1) (F 2)
  γa : a ≠ 0 → gr2 (F 0) (F 1) = gr (F 2) + gr2 (F 1) (F 2)
  γb : a = 0 → b ≠ 0 → gr2 (F 0) (F 1) = gr2 (F 0) (F 2)
  γc : a = 0 → b = 0 → c ≠ 0 → gr2 (F 0) (F 1) = gr2 (F 1) (F 2)
  γ0 : a = 0 → b = 0 → c = 0 → gr2 (F 0) (F 1) = gr2 (G 0) (G 1)
  p5 : gr (F 0) < s * δ → s = 3 ∧ a ≠ 0 ∧ 2 * gr (F 2) = 3 * δ ∧
    5 / 2 * δ + gr2 (G 0) (G 1) ≤ gr (F 0)

lemma gr_deriv {f : P k} (hf : 0 < gr f) (p : Polynomial k) {B : ℝ} (hB : 0 ≤ B)
    (h : gr (Polynomial.aeval f p) ≤ B + gr f) :
    gr (Polynomial.aeval f (Polynomial.derivative p)) ≤ B := by
  rw [gr_aeval1 _ f hf] at h ⊢
  have h1 := Polynomial.natDegree_derivative_le p
  by_cases h0 : p.natDegree = 0
  · have : (Polynomial.derivative p).natDegree = 0 := by omega
    rw [this]; simpa using hB
  · have h2 : (Polynomial.derivative p).natDegree + 1 ≤ p.natDegree := by omega
    have h2' : ((Polynomial.derivative p).natDegree + 1 : ℝ) ≤ p.natDegree := by exact_mod_cast h2
    nlinarith

theorem QuasiSU.form [CharZero k] {F G : Fin 3 → P k} (h : QuasiSU F G) :
    ∃ s δ a b c d ψ, SUForm F G s δ a b c d ψ := by
  -- P1 and P2
  have i10 : Indep2 (G 1) (G 0) := h.indG.i01.symm
  have hφ3 : gr (G 2 - F 2) = gr (F 2) := by
    rw [← gr_neg]; rw [show -(G 2 - F 2) = F 2 - G 2 by ring]; exact gr_sub_of_lt h.su5
  have hF2 := h.indF.gr_pos 2
  have hφ3ne : G 2 - F 2 ≠ 0 := ne_zero_of_gr_pos (by rw [hφ3]; exact hF2)
  obtain ⟨s, hs, hs3, he, hd, hdd, -⟩ := lemma_3_3_ii i10 (by rw [gen_symm]; exact h.su1c)
    (not_formal_of_ne hφ3ne fun a b => by rw [hφ3, add_comm]; exact h.su4b b a)
    h.su3a (by rw [hφ3]; exact h.su4a) h.su3b
  rw [hφ3] at hd
  rw [gr2_symm (G 0) (G 1)] at hd hdd
  set η := gr2 (G 0) (G 1) with hη
  set δ := gr (G 1) / 2 with hδ
  have e1 : gr (G 1) = 2 * δ := by rw [hδ]; ring
  have e0 : gr (G 0) = s * δ := by rw [e1] at he; linarith
  have hδ0 : 0 < δ := by have := h.indG.gr_pos 1; linarith
  have hη0 : 0 < η := gr2_pos h.indG.i01
  have hs3' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
  have hsδ : 3 * δ ≤ s * δ := by nlinarith
  have hF2δ : δ < gr (F 2) := by linarith
  have hF2lt : gr (F 2) < s * δ :=
    lt_of_le_of_ne (e0 ▸ h.su4a) fun hh => h.su4b 1 0 (by rw [e0, hh]; push_cast; ring)
  -- P3 and `g₂`
  obtain ⟨b, d, hbd⟩ := linear_of_mem hF2 h.su1b (by
    refine lt_of_le_of_lt (gr_sub_le_of (d := 2 * δ) e1.le (e1 ▸ h.su2b)) (by linarith))
  have g1 : G 1 = F 1 + C b * F 2 + C d := by linear_combination hbd
  have n2 : gr (F 2) ≠ 2 * δ := fun hh => h.su4b 0 1 (by rw [e1, hh]; push_cast; ring)
  have d1 : gr (F 1) = 2 * δ := by
    by_contra hne
    have hlt : gr (F 1) < 2 * δ := lt_of_le_of_ne (e1 ▸ h.su2b) hne
    have hle : gr (G 1) ≤ max (gr (F 1)) (gr (F 2)) := by
      rw [g1]
      exact gr_add_le_of ((gr_add_le _ _).trans (max_le_max le_rfl (gr_C_mul_le _ _)))
        (by rw [gr_C]; exact le_max_of_le_left (gr_nonneg _))
    by_cases hb : b = 0
    · have : gr (G 1) ≤ gr (F 1) := by
        rw [g1, hb]; simpa using gr_add_le_of le_rfl (by simpa using gr_nonneg (F 1))
      linarith
    · rcases lt_or_gt_of_ne n2 with h1 | h1
      · have := hle.trans_lt (max_lt hlt h1); linarith
      · have : gr (G 1) = gr (F 2) := by
          rw [g1, gr_add_of_lt, gr_add_of_lt', gr_C_mul hb]
          · rw [gr_C_mul hb]; linarith
          · rw [gr_C, gr_add_of_lt' (by rw [gr_C_mul hb]; linarith), gr_C_mul hb]; exact hF2
        linarith
  have hb : b ≠ 0 → gr (F 2) < 2 * δ := fun hb => by
    by_contra hge
    have h1 : 2 * δ < gr (F 2) := lt_of_le_of_ne (not_lt.mp hge) n2.symm
    have : gr (G 1) = gr (F 2) := by
      rw [g1, gr_add_of_lt, gr_add_of_lt', gr_C_mul hb]
      · rw [gr_C_mul hb]; linarith
      · rw [gr_C, gr_add_of_lt' (by rw [gr_C_mul hb]; linarith), gr_C_mul hb]; exact hF2
    linarith
  -- the last part of P12
  have B12 : bracket (G 1) (F 2) = bracket (F 1) (F 2) := by
    rw [g1, br_add_left, br_add_left, br_C_mul_left]; simp
  have γ12 : s * δ + η ≤ gr2 (F 1) (F 2) := by
    have e : bracket (F 1) (F 2) = bracket (G 2 - F 2) (G 1) + bracket (G 1) (G 2) := by
      rw [← B12, br_sub_left, br_swap (F 2) (G 1), br_swap (G 2) (G 1)]; abel
    have h1 : s * δ + η ≤ grB (bracket (G 2 - F 2) (G 1)) := by simpa [hδ, gr2_eq] using hdd
    have h2 : grB (bracket (G 1) (G 2)) < s * δ + η := by
      have := gr2_le_add (G 1) (G 2)
      have := h.su6
      rw [gr2_eq] at *; linarith
    rw [gr2_eq, e, grB_add_left (h2.trans_le h1)]; exact h1
  have i12 := h.indF.i12
  -- P4 and `g₁`
  have hs1 : gr (G 0 - F 0) ≤ s * δ := gr_sub_le_of e0.le (e0 ▸ h.su2a)
  have hform : Formal (F 1) (F 2) (G 0 - F 0) := by
    by_contra hc
    have := lemma_3_3_i i12 h.su1a hc (fun l hl => by
        rw [d1] at hl
        rcases Nat.lt_or_ge l 2 with h2 | h2
        · interval_cases l
          · simp at hl; linarith
          · exact n2 (by push_cast at hl; linarith)
        · have : (2 : ℝ) ≤ l := by exact_mod_cast h2
          nlinarith)
      (fun l hl => h.su4b 0 l (by rw [hl, d1, e1]; push_cast; ring))
    linarith
  obtain ⟨a, c, ψ, hψ, hψg, hg0, ha⟩ := lemma_4_1_i hs hs3 hδ0 d1 (by linarith) hform hs1
  have g0 : G 0 = F 0 + C a * F 2 ^ 2 + C c * F 2 + ψ := by linear_combination hg0
  -- P12
  obtain ⟨p, hp⟩ := mem_adjoin1.mp hψ
  set ψ1 := Polynomial.aeval (F 1) (Polynomial.derivative p) with hψ1
  have hψ1g : gr ψ1 ≤ ((s : ℝ) - 3) * δ :=
    gr_deriv (by rw [d1]; linarith) p (by nlinarith) (by rw [hp, d1]; linarith)
  set B := bracket (F 1) (F 2) with hB
  have hBne : B ≠ 0 := indep2_iff.mp i12
  have hBg : grB B = gr2 (F 1) (F 2) := rfl
  have E02 : bracket (G 0) (F 2) = bracket (F 0) (F 2) + ψ1 • B := by
    rw [g0, ← hp]
    simp only [br_add_left, br_C_mul_left, br_sq_left, br_self, smul_zero, add_zero, br_aeval_left]
    rfl
  have γG : gr2 (G 0) (F 2) = ((s : ℝ) - 2) * δ + gr2 (F 1) (F 2) := by
    have hG12 : gr2 (G 1) (F 2) = gr2 (F 1) (F 2) := by rw [gr2_eq, B12, gr2_eq]
    have j12 : Indep2 (G 1) (F 2) := by rw [indep2_iff, B12]; exact hBne
    have j02 : Indep2 (G 0) (F 2) := by
      rw [indep2_iff]
      intro h0
      rw [E02] at h0
      refine h.indF (triple_zero_of_smul (p := -ψ1) ?_)
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    have key1 := lemma_3_4 h.indG.i01 j02 j12
    have key2 := lemma_3_4 h.indG.i01.symm j12 j02
    rw [gr2_symm (G 0) (G 1)] at key2
    rw [hG12, e0, e1] at key1 key2
    have h3 : gr (F 2) + η < s * δ + gr2 (F 1) (F 2) := by linarith
    rcases le_max_iff.mp key1 with h1 | h1
    · rcases le_max_iff.mp key2 with h2 | h2
      · linarith
      · linarith
    · linarith
  have γ02 : gr2 (F 0) (F 2) = ((s : ℝ) - 2) * δ + gr2 (F 1) (F 2) := by
    have hsm : grB (-(ψ1 • B)) < grB (bracket (G 0) (F 2)) := by
      rw [grB_neg, ← gr2_eq, γG]
      have := grB_smul_le ψ1 B
      rw [hBg] at this
      linarith
    rw [← γG, gr2_eq, gr2_eq, show bracket (F 0) (F 2) = bracket (G 0) (F 2) + -(ψ1 • B) by
      rw [E02]; abel, grB_add_left hsm]
  have E01 : bracket (F 0) (F 1) = bracket (G 0) (G 1) + (C (2 * a) * F 2) • B +
      (C c : P k) • B - (C b : P k) • (bracket (F 0) (F 2) + ψ1 • B) := by
    have e1 : bracket (G 0) (G 1) = bracket (G 0) (F 1) + (C b : P k) • bracket (G 0) (F 2) := by
      rw [br_swap (G 0) (G 1), g1, br_add_left, br_add_left, br_C_mul_left, br_C_left,
        br_swap (F 1) (G 0), br_swap (F 2) (G 0), smul_neg]
      abel
    have e2 : bracket (G 0) (F 1) = bracket (F 0) (F 1) - (C (2 * a) * F 2) • B
        - (C c : P k) • B := by
      rw [g0, ← hp]
      simp only [br_add_left, br_C_mul_left, br_sq_left, br_self, smul_zero, add_zero,
        br_aeval_left, br_swap (F 2) (F 1), smul_neg, smul_smul]
      rw [show (C a * (2 * F 2) : P k) = C (2 * a) * F 2 by rw [map_mul, map_ofNat]; ring]
      rw [hB]; abel
    rw [e1, e2, E02]; abel
  have hγ : 0 < gr2 (F 1) (F 2) := gr2_pos i12
  have hψB : grB (ψ1 • B) ≤ ((s : ℝ) - 3) * δ + gr2 (F 1) (F 2) :=
    (grB_smul_le _ _).trans (by rw [hBg]; linarith)
  have hcB (x : k) : grB ((C x : P k) • B) ≤ gr2 (F 1) (F 2) :=
    (grB_smul_le _ _).trans (by rw [hBg, gr_C, zero_add])
  have h02 : grB (bracket (F 0) (F 2)) = ((s : ℝ) - 2) * δ + gr2 (F 1) (F 2) := γ02
  have hAη : grB (bracket (G 0) (G 1)) = η := rfl
  refine ⟨s, δ, a, b, c, d, ψ, hs, hs3, hδ0, e0, e1, d1, g1, g0, hψ, hψg, by linarith, hF2lt,
    hη0, ha, ?_, γ12, γ02, ?_, ?_, ?_, ?_, ?_⟩
  · intro hb0
    refine ⟨?_, hb hb0⟩
    have h1 := hb hb0
    have : (s : ℝ) < 4 := by
      have : (s : ℝ) * δ < 4 * δ := by linarith
      exact lt_of_mul_lt_mul_right this hδ0.le
    have : s < 4 := by exact_mod_cast this
    omega
  · intro ha0
    have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha0
    have htop : grB ((C (2 * a) * F 2) • B) = gr (F 2) + gr2 (F 1) (F 2) := by
      rw [grB_smul (mul_ne_zero (by simpa using h2a) (h.indF.ne_zero 2)) hBne, gr_C_mul h2a, hBg]
    rw [gr2_eq, E01, show bracket (G 0) (G 1) + (C (2 * a) * F 2) • B + (C c : P k) • B
        - (C b : P k) • (bracket (F 0) (F 2) + ψ1 • B) = (C (2 * a) * F 2) • B +
        (bracket (G 0) (G 1) + ((C c : P k) • B + -((C b : P k) • (bracket (F 0) (F 2) + ψ1 • B))))
        by abel, grB_add_left, htop]
    rw [htop]
    refine (grB_add_le _ _).trans_lt (max_lt (by rw [hAη]; linarith)
      ((grB_add_le _ _).trans_lt (max_lt ((hcB c).trans_lt (by linarith)) ?_)))
    rw [grB_neg]
    refine (grB_smul_le _ _).trans_lt ?_
    rw [gr_C, zero_add]
    refine (grB_add_le _ _).trans_lt (max_lt (by rw [h02]; linarith) (hψB.trans_lt (by linarith)))
  · intro ha0 hb0
    have htop : grB (-((C b : P k) • bracket (F 0) (F 2))) = gr2 (F 0) (F 2) := by
      rw [grB_neg, grB_smul (by simpa using hb0) (indep2_iff.mp h.indF.i20.symm), gr_C, zero_add]
      rfl
    rw [gr2_eq, E01, ha0, show bracket (G 0) (G 1) + (C (2 * 0) * F 2) • B + (C c : P k) • B
        - (C b : P k) • (bracket (F 0) (F 2) + ψ1 • B) = -((C b : P k) • bracket (F 0) (F 2)) +
        (bracket (G 0) (G 1) + ((C c : P k) • B + -((C b : P k) • (ψ1 • B))))
        by rw [mul_zero, map_zero, zero_mul, zero_smul, smul_add]; abel, grB_add_left, htop]
    rw [htop, γ02]
    refine (grB_add_le _ _).trans_lt (max_lt (by rw [hAη]; linarith)
      ((grB_add_le _ _).trans_lt (max_lt ((hcB c).trans_lt (by linarith)) ?_)))
    rw [grB_neg]
    refine (grB_smul_le _ _).trans_lt ?_
    rw [gr_C, zero_add]
    exact hψB.trans_lt (by linarith)
  · intro ha0 hb0 hc0
    have htop : grB ((C c : P k) • B) = gr2 (F 1) (F 2) := by
      rw [grB_smul (by simpa using hc0) hBne, gr_C, zero_add]; rfl
    rw [gr2_eq, E01, ha0, hb0, show bracket (G 0) (G 1) + (C (2 * 0) * F 2) • B + (C c : P k) • B
        - (C 0 : P k) • (bracket (F 0) (F 2) + ψ1 • B) = (C c : P k) • B + bracket (G 0) (G 1)
        by rw [mul_zero, map_zero, zero_mul, zero_smul, zero_smul]; abel, grB_add_left, htop]
    rw [htop, hAη]; linarith
  · intro ha0 hb0 hc0
    rw [gr2_eq, E01, ha0, hb0, hc0]
    simp [gr2_eq]
  · intro hlt
    have h1 : gr (G 0 - F 0) = s * δ := by rw [gr_sub_of_lt (by rw [e0]; exact hlt), e0]
    have ha0 : a ≠ 0 := by
      intro ha0
      have : gr (G 0 - F 0) < s * δ := by
        rw [hg0, ha0]
        simp only [map_zero, zero_mul, zero_add]
        exact gr_add_lt_of ((gr_C_mul_le _ _).trans_lt hF2lt) (hψg.trans_lt (by linarith))
      linarith
    obtain ⟨hs', h32⟩ := ha ha0
    have h3 : 2 * gr (F 2) = 3 * δ := by
      by_contra hne
      have hlt2 : 2 * gr (F 2) < 3 * δ := lt_of_le_of_ne h32 hne
      have : gr (G 0 - F 0) < s * δ := by
        rw [hg0]
        refine gr_add_lt_of (gr_add_lt_of ((gr_C_mul_le _ _).trans_lt ?_)
          ((gr_C_mul_le _ _).trans_lt hF2lt)) (hψg.trans_lt (by linarith))
        rw [gr_pow]; push_cast; rw [hs']; push_cast; linarith
      linarith
    refine ⟨hs', ha0, h3, ?_⟩
    have h4 := gr2_le_add (F 0) (F 2)
    rw [γ02] at h4
    have hs'' : (s : ℝ) = 3 := by exact_mod_cast hs'
    rw [hs''] at h4 γ12
    linarith
end NagataWild
