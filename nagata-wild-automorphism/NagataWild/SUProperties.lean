/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.SUPair

/-!
# Consequences of the normal form

P6, P7, P9, P10, 4.4(i), 5.1(i), (iii) and (iv), and 5.2 for quasi reductions, of Kuroda,
arXiv:0801.0117v2, in rank 3.
-/

@[expose] public noncomputable section

open MvPolynomial
namespace NagataWild
open Nagata Brackets
variable {k : Type*} [Field k] {F G : Fin 3 → P k}

/-- `a = b = c = 0` in P11. -/
def Trivial (F G : Fin 3 → P k) : Prop :=
  G 0 - F 0 ∈ Algebra.adjoin k {F 1} ∧ ∃ c : k, G 1 = F 1 + C c

namespace SUForm
variable {s : ℕ} {δ : ℝ} {a b c d : k} {ψ : P k}

lemma s3' (h : SUForm F G s δ a b c d ψ) : (3 : ℝ) ≤ s := by exact_mod_cast h.s3

/-- P7. -/
lemma p7 (h : SUForm F G s δ a b c d ψ) (hq : QuasiSU F G) :
    gr (F 1) < gr (F 0) ∧ gr (F 2) < gr (F 0) ∧ gr (F 0) ≤ s * δ ∧ 5 / 2 * δ < gr (F 0) ∧
      δ < gr (F 2) := by
  have h1 := h.s3'
  have h2 := h.δpos
  have h3 : 3 * δ ≤ s * δ := by nlinarith
  have h4 := h.d1
  have h5 := h.d2
  have h6 := h.ηpos
  have h7 := h.d2lt
  have h0 : gr (F 0) ≤ s * δ := h.e0 ▸ hq.su2a
  rcases lt_or_eq_of_le h0 with hlt | he
  · obtain ⟨-, -, h8, h9⟩ := h.p5 hlt
    refine ⟨by linarith, by linarith, h0, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, h0, by linarith, by linarith⟩

lemma trivial (h : SUForm F G s δ a b c d ψ) (ha : a = 0) (hb : b = 0) (hc : c = 0) :
    Trivial F G := by
  refine ⟨?_, d, ?_⟩
  · rw [h.g0, ha, hc]; simpa using h.ψmem
  · rw [h.g1, hb]; simp

lemma γ_not_trivial (h : SUForm F G s δ a b c d ψ) (ht : ¬ Trivial F G) :
    gr2 (F 1) (F 2) ≤ gr2 (F 0) (F 1) := by
  have h1 := h.s3'
  have h2 := h.δpos
  have h3 : 3 * δ ≤ s * δ := by nlinarith
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · exact absurd (h.trivial ha hb hc) ht
      · exact (h.γc ha hb hc).ge
    · rw [h.γb ha hb, h.γ02]; linarith
  · rw [h.γa ha]; linarith [gr_nonneg (F 2)]
end SUForm

variable [CharZero k]

theorem p1 (h : QuasiSU F G) : ∃ s : ℕ, Odd s ∧ 2 * gr (G 0) = s * gr (G 1) := by
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  exact ⟨s, f.odd, by rw [f.e0, f.e1]; ring⟩

theorem p3 (h : QuasiSU F G) : gr (F 1) = gr (G 1) := by
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  rw [f.d1, f.e1]

theorem p6 (h : QuasiSU F G) : grT G < grT F := by
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  have h0 : gr (F 0) ≤ s * δ := f.e0 ▸ h.su2a
  have h5 := h.su5
  have h6 := h.su6
  have e0 := f.e0
  have e1 := f.e1
  have d1 := f.d1
  unfold grT
  rcases lt_or_eq_of_le h0 with hlt | he
  · obtain ⟨hs, -, h8, h9⟩ := f.p5 hlt
    subst hs
    push_cast at e0
    linarith
  · linarith

/-- P9. -/
theorem p9 (h : QuasiSU F G) {φ : P k} (hφ : φ ∈ gen (F 0) (F 2)) (hle : gr φ ≤ gr (F 1)) :
    ∃ b d : k, φ = C b * F 2 + C d := by
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  obtain ⟨h1, h2, h3, h4, h5⟩ := f.p7 h
  have hs := f.s3'
  have hδ := f.δpos
  have hd1 := f.d1
  by_cases hF : Formal (F 0) (F 2) φ
  · exact lemma_4_1_ii hF (hle.trans_lt h1) (by linarith)
  exfalso
  obtain ⟨p, q, hp, hq, -, hpq, hi, -⟩ := lemma_3_2 h.indF.i20.symm hφ hF
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp2 : (2 : ℝ) ≤ p := by
    have : p ≠ 1 := by
      rintro rfl
      push_cast at hpq
      nlinarith
    exact_mod_cast (show 2 ≤ p by omega)
  have h02 := f.γ02
  have h12 := f.γ12
  have hη := f.ηpos
  rcases lt_or_eq_of_le h3 with hlt | he
  · obtain ⟨hs, -, h8, h9⟩ := f.p5 hlt
    subst hs
    push_cast at h02 h12
    nlinarith
  · have hsδ : 3 * δ ≤ s * δ := by nlinarith
    have : 2 * gr (F 2) ≤ q * gr (F 0) := by
      rw [← hpq]; exact mul_le_mul_of_nonneg_right hp2 (gr_nonneg _)
    have h10 : gr (F 0) ≤ q * gr (F 0) := by nlinarith
    linarith

/-- P10. -/
theorem p10 (h : QuasiSU F G) (ht : ¬ Trivial F G) {φ : P k} (hφ : φ ∈ gen (F 0) (F 1))
    (hle : gr φ < gr (F 0)) : φ ∈ Algebra.adjoin k {F 1} := by
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  obtain ⟨h1, h2, h3, h4, h5⟩ := f.p7 h
  have hδ := f.δpos
  have hd1 := f.d1
  have hF : Formal (F 1) (F 0) φ := by
    by_contra hF
    have := lemma_3_3_i h.indF.i01.symm (by rwa [gen_symm]) hF
      (fun l hl => by
        rcases Nat.eq_zero_or_pos l with rfl | h0
        · simp at hl; linarith
        · have : (1 : ℝ) ≤ l := by exact_mod_cast h0
          nlinarith)
      (fun l hl => by
        rw [hd1] at hl
        rcases lt_or_eq_of_le h3 with hlt | he
        · obtain ⟨hs, -, -, -⟩ := f.p5 hlt
          subst hs
          push_cast at hlt
          rcases Nat.lt_or_ge l 2 with h0 | h0
          · have : (l : ℝ) ≤ 1 := by exact_mod_cast (show l ≤ 1 by omega)
            nlinarith
          · have : (2 : ℝ) ≤ l := by exact_mod_cast h0
            nlinarith
        · rw [he] at hl
          have : (s : ℝ) = 2 * l := by
            apply mul_right_cancel₀ hδ.ne'; linarith
          have : s = 2 * l := by exact_mod_cast this
          obtain ⟨r, hr⟩ := f.odd
          omega)
    have h6 := f.γ_not_trivial ht
    rw [gr2_symm] at this
    linarith [f.γ12, f.ηpos]
  obtain ⟨c', ψ', hψ', -, he, hc'⟩ := lemma_4_1_iii hF (h.indF.gr_pos 1) h1 hle.le
  rw [he, hc' hle]; simpa using hψ'

omit [CharZero k] in
lemma adjoin_add_C (f : P k) (c : k) : f ∈ Algebra.adjoin k {f + C c} := by
  have h := sub_mem (Algebra.subset_adjoin (Set.mem_singleton (f + C c)))
    (C_mem (Algebra.adjoin k {f + C c}) c)
  rwa [add_sub_cancel_right] at h

/-- 4.4(i), with the same `G`. -/
theorem p44 (h : QuasiSU F G) {i : Fin 3} {q : P k} (hq : q ∈ others F i)
    (hle : gr (F i + q) ≤ gr (F i)) (ht : i = 2 → ¬ Trivial F G) :
    QuasiSU (Function.update F i (F i + q)) G := by
  have hind := h.indF.update hq
  have hqle : gr q ≤ gr (F i) := by
    have : q = (F i + q) - F i := by ring
    rw [this]; exact gr_sub_le_of hle le_rfl
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [others_0] at hq
    refine ⟨hind, h.indG, ?_, ?_, ?_, ?_, ?_, h.su3a, h.su3b, ?_, ?_, ?_, h.su6⟩ <;> simp
    · have : G 0 - (F 0 + q) = (G 0 - F 0) - q := by ring
      rw [this]; exact sub_mem h.su1a hq
    · exact h.su1b
    · exact h.su1c
    · exact hle.trans h.su2a
    · exact h.su2b
    · exact h.su4a
    · exact h.su4b
    · exact h.su5
  · rw [others_1] at hq
    obtain ⟨b', d', rfl⟩ := p9 h hq hqle
    have hmem : C b' * F 2 + C d' ∈ Algebra.adjoin k {F 2} :=
      add_mem (mul_mem (C_mem _ _) (Algebra.subset_adjoin (by simp))) (C_mem _ _)
    refine ⟨hind, h.indG, ?_, ?_, ?_, ?_, ?_, h.su3a, h.su3b, ?_, ?_, ?_, h.su6⟩ <;> simp
    · have : gen (F 1) (F 2) ≤ gen (F 1 + (C b' * F 2 + C d')) (F 2) := by
        refine Algebra.adjoin_le ?_
        rintro x (rfl | rfl)
        · have e : F 1 = (F 1 + (C b' * F 2 + C d')) - (C b' * F 2 + C d') := by ring
          have := sub_mem (left_mem_gen (F 1 + (C b' * F 2 + C d')) (F 2))
            (adjoin1_le_right (F 1 + (C b' * F 2 + C d')) (F 2) hmem)
          rwa [← e] at this
        · exact right_mem_gen _ _
      exact this h.su1a
    · have : G 1 - (F 1 + (C b' * F 2 + C d')) = (G 1 - F 1) - (C b' * F 2 + C d') := by ring
      rw [this]; exact sub_mem h.su1b hmem
    · exact h.su1c
    · exact h.su2a
    · exact hle.trans h.su2b
    · exact h.su4a
    · exact h.su4b
    · exact h.su5
  · rw [others_2] at hq
    have ht := ht rfl
    obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
    obtain ⟨h1, h2, h3, h4, h5⟩ := f.p7 h
    have hq1 := p10 h ht hq (hqle.trans_lt h2)
    have hne : gr q ≠ gr (F 2) := by
      obtain ⟨n, hn⟩ := gr_mem_adjoin1 (h.indF.gr_pos 1) hq1
      intro he
      refine h.su4b 0 n ?_
      rw [← he, hn, f.d1, f.e1]; push_cast; ring
    have hgr : gr (F 2 + q) = gr (F 2) := gr_add_of_lt (lt_of_le_of_ne hqle hne)
    -- either `q` or `g₂ - f₂` is constant
    have hcase : (∃ e : k, q = C e) ∨ b = 0 := by
      by_cases hb : b = 0
      · exact Or.inr hb
      left
      apply const_of_mem hq1
      have := (f.hb hb).2
      rw [f.d1]; linarith
    have hq12 : q ∈ gen (G 0) (G 1) := by
      rcases hcase with ⟨e, rfl⟩ | hb
      · exact C_mem _ _
      · have hG1 : G 1 = F 1 + C d := by rw [f.g1, hb]; simp
        have : Algebra.adjoin k {F 1} ≤ gen (G 0) (G 1) := by
          refine Algebra.adjoin_le ?_
          rintro x rfl
          rw [hG1]
          exact adjoin1_le_right _ _ (adjoin_add_C (F 1) d)
        exact this hq1
    refine ⟨hind, h.indG, ?_, ?_, ?_, ?_, ?_, h.su3a, h.su3b, ?_, ?_, ?_, h.su6⟩ <;> simp
    · have : gen (F 1) (F 2) ≤ gen (F 1) (F 2 + q) := by
        refine Algebra.adjoin_le ?_
        rintro x (rfl | rfl)
        · exact left_mem_gen _ _
        · have e : F 2 = (F 2 + q) - q := by ring
          have := sub_mem (right_mem_gen (F 1) (F 2 + q)) (adjoin1_le_left (F 1) (F 2 + q) hq1)
          rwa [← e] at this
      exact this h.su1a
    · rcases hcase with ⟨e, rfl⟩ | hb
      · have : Algebra.adjoin k {F 2} ≤ Algebra.adjoin k {F 2 + C e} := by
          refine Algebra.adjoin_le ?_
          rintro x rfl
          exact adjoin_add_C _ _
        exact this h.su1b
      · have hG1 : G 1 - F 1 = C d := by rw [f.g1, hb]; simp
        rw [hG1]; exact C_mem _ _
    · have : G 2 - (F 2 + q) = (G 2 - F 2) - q := by ring
      rw [this]; exact sub_mem h.su1c hq12
    · exact h.su2a
    · exact h.su2b
    · rw [hgr]; exact h.su4a
    · rw [hgr]; exact h.su4b
    · rw [hgr]; exact h.su5

/-! ### 5.1 and 5.2 -/

omit [CharZero k] in
lemma perm_cases (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 = 0) :
    σ = 1 ∨ (σ 1 = 2 ∧ σ 2 = 1) := by
  revert σ; decide

/-- 5.1(i). -/
theorem p51_i {σ : Equiv.Perm (Fin 3)} (h : QuasiSU (F ∘ σ) G) (h1 : gr (F 1) < gr (F 0))
    (h2 : gr (F 2) < gr (F 0)) : σ 0 = 0 := by
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  obtain ⟨g1, g2, -⟩ := f.p7 h
  simp only [Function.comp] at g1 g2
  by_contra hne
  have h3 : σ 1 = 0 ∨ σ 2 = 0 := by clear * - hne; revert σ; decide
  have hmax : ∀ i, gr (F i) ≤ gr (F 0) := by
    intro i; fin_cases i <;> simp [h1.le, h2.le]
  rcases h3 with h3 | h3
  · rw [h3] at g1; exact absurd (hmax _) (not_le.mpr g1)
  · rw [h3] at g2; exact absurd (hmax _) (not_le.mpr g2)

/-- 5.2 for quasi reductions. -/
theorem p52 {σ : Equiv.Perm (Fin 3)} (h : QuasiSU (F ∘ σ) G) (h1 : gr (F 1) < gr (F 0))
    (h2 : gr (F 2) < gr (F 0)) (h3 : gr2 (F 0) (F 1) < gr (F 0)) : σ = 1 ∧ Trivial F G := by
  have hσ := p51_i h h1 h2
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  have h4 := (f.p7 h).2.2.1
  have hs := f.s3'
  have hδ := f.δpos
  have h5 := f.γ12
  have h6 := f.γ02
  have h7 := f.ηpos
  have h8 : 3 * δ ≤ s * δ := by nlinarith
  rcases perm_cases σ hσ with rfl | ⟨h9, h10⟩
  · refine ⟨rfl, ?_⟩
    by_contra ht
    have := f.γ_not_trivial ht
    simp only [Function.comp, Equiv.Perm.coe_one, id] at *
    linarith
  · simp only [Function.comp, hσ, h9, h10] at *
    linarith

/-- 5.1(iii), in the form used in the case of 5.4 with cancellation. -/
theorem p51_iii {σ : Equiv.Perm (Fin 3)} (h : QuasiSU (F ∘ σ) G) (h1 : gr (F 2) < gr (F 1))
    (h2 : gr (F 1) < gr (F 0)) (h3 : 2 * gr (F 0) < 3 * gr (F 1)) :
    3 * gr (F 1) = 4 * gr (F 2) ∨ ∃ r : ℕ, Odd r ∧ 3 ≤ r ∧ 2 * gr (F 0) = r * gr (F 2) := by
  have hσ := p51_i h h2 (h1.trans h2)
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  have h4 := (f.p7 h).2.2.1
  have hs := f.s3'
  have hδ := f.δpos
  have h8 : 3 * δ ≤ s * δ := by nlinarith
  have hd1 := f.d1
  have hp5 := f.p5
  rcases perm_cases σ hσ with rfl | ⟨h9, h10⟩
  · left
    simp only [Function.comp, Equiv.Perm.coe_one, id] at *
    obtain ⟨-, -, h11, -⟩ := hp5 (by linarith)
    linarith
  · right
    simp only [Function.comp, hσ, h9, h10] at *
    refine ⟨s, f.odd, f.s3, ?_⟩
    rcases lt_or_eq_of_le h4 with hlt | he
    · obtain ⟨-, -, h11, -⟩ := hp5 hlt
      linarith
    · rw [he, hd1]; ring

/-- 5.1(iv). -/
theorem p51_iv {σ : Equiv.Perm (Fin 3)} (h : QuasiSU (F ∘ σ) G)
    (h1 : gr2 (F 1) (F 2) < gr2 (F 0) (F 2)) (h2 : gr2 (F 0) (F 2) < gr2 (F 0) (F 1)) :
    (σ = 1 ∧ 2 * gr (G 0) = 3 * gr (F 1)) ∨
      ∃ r : ℕ, Odd r ∧ 2 * gr (F 1) = r * gr (F 2) := by
  obtain ⟨s, δ, a, b, c, d, ψ, f⟩ := h.form
  have h4 := f.p7 h
  have hs := f.s3'
  have hδ := f.δpos
  have h8 : 3 * δ ≤ s * δ := by nlinarith
  have hd1 := f.d1
  have hγ12 := f.γ12
  have hγ02 := f.γ02
  have hη := f.ηpos
  have hd2 := f.d2
  have hγb := f.γb
  have hγc := f.γc
  have hγa := f.γa
  have hγ0 := f.γ0
  have hp5 := f.p5
  have e0 := f.e0
  -- the six permutations, by the values of `σ`
  have hsym : ∀ i j, gr2 (F i) (F j) = gr2 (F j) (F i) := fun i j => gr2_symm _ _
  have hcases : σ = 1 ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      ((σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
       (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0)) := by
    clear * -; revert σ; decide
  have s10 := hsym 1 0
  have s20 := hsym 2 0
  have s21 := hsym 2 1
  rcases hcases with rfl | ⟨a0, a1, a2⟩ | hc
  · left
    refine ⟨rfl, ?_⟩
    simp only [Function.comp, Equiv.Perm.coe_one, id] at *
    have ha : a ≠ 0 := by
      intro ha
      by_cases hb : b = 0
      · by_cases hc : c = 0
        · have := hγ0 ha hb hc; linarith
        · have := hγc ha hb hc; linarith
      · have := hγb ha hb; linarith
    have hs' := (f.ha ha).1
    subst hs'
    push_cast at e0
    linarith
  · right
    simp only [Function.comp, a0, a1, a2] at *
    have ha : a = 0 := by
      by_contra ha
      have := hγa ha
      linarith
    refine ⟨s, f.odd, ?_⟩
    rcases lt_or_eq_of_le h4.2.2.1 with hlt | he
    · exact absurd ha (hp5 hlt).2.1
    · rw [he, hd1]; ring
  · exfalso
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · by_cases hc0 : c = 0
        · have hg := hγ0 ha hb hc0
          rcases hc with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
            simp only [Function.comp, a0, a1, a2] at * <;> linarith
        · have hg := hγc ha hb hc0
          rcases hc with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
            simp only [Function.comp, a0, a1, a2] at * <;> linarith
      · have hg := hγb ha hb
        rcases hc with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
          simp only [Function.comp, a0, a1, a2] at * <;> linarith
    · have hg := hγa ha
      rcases hc with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        simp only [Function.comp, a0, a1, a2] at * <;> linarith

end NagataWild
