/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.Basic

/-!
# Degree inequalities

The inequalities of §3 of Kuroda, arXiv:0801.0117v2. Its 3.1 and 3.4 are Theorems 2.1 and 5.2
of arXiv:0707.1361v1.
-/

@[expose] public noncomputable section

open MvPolynomial
namespace NagataWild
open Nagata
variable {k : Type*} [Field k]

/-! ### The chain rule -/

lemma chain_euler (Φ : MvPolynomial (Fin 2) k) (f g : P k) (i : Fin 3) :
    euler i (aeval ![f,g] Φ) =
      aeval ![f,g] (pderiv 0 Φ) * euler i f +
        aeval ![f,g] (pderiv 1 Φ) * euler i g := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [euler]
  | add a b ha hb => simp [euler_add, ha, hb, add_mul]; ring
  | mul_X a j ha =>
    fin_cases j <;> simp [euler_mul, ha] <;> ring

lemma bracket_chain (Φ : MvPolynomial (Fin 2) k) (f g : P k) (i j : Fin 3) :
    bracket f (aeval ![f,g] Φ) i j = aeval ![f,g] (pderiv 1 Φ) * bracket f g i j := by
  simp only [bracket, chain_euler]; ring

lemma triple_chain (Φ : MvPolynomial (Fin 2) k) (f g h : P k) :
    triple f h (h + aeval ![f,g] Φ) = aeval ![f,g] (pderiv 1 Φ) * triple f h g := by
  simp only [triple, bracket, euler_add, chain_euler]; ring

lemma triple_chain' (Φ : MvPolynomial (Fin 2) k) (f g h : P k) :
    triple f h (aeval ![f,g] Φ) = aeval ![f,g] (pderiv 1 Φ) * triple f h g := by
  simp only [triple, bracket, chain_euler]; ring

lemma triple_gen {f g q : P k} (hq : q ∈ gen f g) : triple f g q = 0 := by
  obtain ⟨Φ, rfl⟩ := mem_gen.mp hq
  simp only [triple, bracket, chain_euler]; ring

lemma triple_add (f g h q : P k) : triple f g (h + q) = triple f g h + triple f g q := by
  simp only [triple, bracket, euler_add]; ring

lemma chain_euler3 (Φ : P k) (F : Fin 3 → P k) (i : Fin 3) :
    euler i (aeval F Φ) = aeval F (pderiv 0 Φ) * euler i (F 0) +
      aeval F (pderiv 1 Φ) * euler i (F 1) + aeval F (pderiv 2 Φ) * euler i (F 2) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [euler]
  | add a b ha hb => simp [euler_add, ha, hb, add_mul]; ring
  | mul_X a j ha =>
    fin_cases j <;> simp [euler_mul, ha] <;> ring

/-! ### Elementary changes -/

/-- Adding an element of `others F i` to `F i` preserves `df₀ ∧ df₁ ∧ df₂ ≠ 0`. -/
lemma Indep3.update {F : Fin 3 → P k} (h : Indep3 F) {i : Fin 3} {q : P k} (hq : q ∈ others F i) :
    Indep3 (Function.update F i (F i + q)) := by
  have h' : triple (F 0) (F 1) (F 2) ≠ 0 := h
  have c1 (a b c : P k) : triple a b c = triple b c a := by simp only [triple, bracket]; ring
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [others_0] at hq
    have : triple (F 0 + q) (F 1) (F 2) = triple (F 0) (F 1) (F 2) := by
      rw [c1, triple_add, triple_gen hq, add_zero, ← c1]
    simpa [Indep3, this] using h'
  · rw [others_1, gen_symm] at hq
    have : triple (F 0) (F 1 + q) (F 2) = triple (F 0) (F 1) (F 2) := by
      rw [← c1, triple_add, triple_gen hq, add_zero, c1]
    simpa [Indep3, this] using h'
  · rw [others_2] at hq
    have : triple (F 0) (F 1) (F 2 + q) = triple (F 0) (F 1) (F 2) := by
      rw [triple_add, triple_gen hq, add_zero]
    simpa [Indep3, this] using h'

/-- The coordinates of an automorphism satisfy `df₀ ∧ df₁ ∧ df₂ ≠ 0`. -/
lemma indep3_coords (e : P k ≃ₐ[k] P k) : Indep3 (coords e) := by
  intro h0
  have hX (i : Fin 3) : (X i : P k) = aeval (coords e) (e.symm (X i)) := by
    have : (aeval (coords e) : P k →ₐ[k] P k) = e.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro j; simp [coords]
    rw [this]; simp
  have hz : triple (X 0 : P k) (X 1) (X 2) = 0 := by
    rw [hX 0, hX 1, hX 2]
    generalize e.symm (X 0) = a
    generalize e.symm (X 1) = b
    generalize e.symm (X 2) = c
    have key : triple (aeval (coords e) a) (aeval (coords e) b) (aeval (coords e) c) =
        (aeval (coords e) (pderiv 0 a) * (aeval (coords e) (pderiv 1 b) * aeval (coords e)
            (pderiv 2 c)
          - aeval (coords e) (pderiv 2 b) * aeval (coords e) (pderiv 1 c))
        - aeval (coords e) (pderiv 1 a) * (aeval (coords e) (pderiv 0 b) * aeval (coords e)
            (pderiv 2 c)
          - aeval (coords e) (pderiv 2 b) * aeval (coords e) (pderiv 0 c))
        + aeval (coords e) (pderiv 2 a) * (aeval (coords e) (pderiv 0 b) * aeval (coords e)
            (pderiv 1 c)
          - aeval (coords e) (pderiv 1 b) * aeval (coords e) (pderiv 0 c))) *
        triple (coords e 0) (coords e 1) (coords e 2) := by
      simp only [triple, bracket, chain_euler3]; ring
    rw [key, h0, mul_zero]
  have hv : triple (X 0 : P k) (X 1) (X 2) = X 0 * (X 1 * X 2) := by
    simp [triple, bracket, euler]
  rw [hv] at hz
  exact mul_ne_zero (X_ne_zero _) (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) hz

/-! ### Cancellation -/

/-- `φ` is a polynomial in `f, g` none of whose monomials exceeds the degree of `φ`. -/
def Formal (f g φ : P k) : Prop :=
  ∃ Φ : MvPolynomial (Fin 2) k, φ = aeval ![f, g] Φ ∧
    ∀ u ∈ Φ.support, u 0 * gr f + u 1 * gr g ≤ gr φ

lemma aeval_sum2 (Φ : MvPolynomial (Fin 2) k) (f g : P k) :
    aeval ![f, g] Φ = ∑ u ∈ Φ.support, C (Φ.coeff u) * (f ^ u 0 * g ^ u 1) := by
  conv_lhs => rw [Φ.as_sum, map_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [aeval_monomial, Finsupp.prod_pow]
  simp [Fin.prod_univ_two, MvPolynomial.algebraMap_eq]

lemma gr_term_le (c : k) (f g : P k) (i j : ℕ) :
    gr (C c * (f ^ i * g ^ j)) ≤ i * gr f + j * gr g := by
  refine (gr_C_mul_le _ _).trans ((gr_mul_le _ _).trans ?_)
  rw [gr_pow, gr_pow]

lemma Formal.exists_eq {f g φ : P k} (h : Formal f g φ) (hφ : φ ≠ 0) :
    ∃ a b : ℕ, gr φ = a * gr f + b * gr g := by
  obtain ⟨Φ, he, hle⟩ := h
  by_contra hn
  push Not at hn
  have hlt : ∀ u ∈ Φ.support, (u 0 : ℝ) * gr f + u 1 * gr g < gr φ :=
    fun u hu => lt_of_le_of_ne (hle u hu) (hn _ _).symm
  have hs : Φ.support.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    apply hφ; rw [he, aeval_sum2, hs, Finset.sum_empty]
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image Φ.support
    (fun u => (u 0 : ℝ) * gr f + u 1 * gr g) hs
  have : gr φ ≤ v 0 * gr f + v 1 * gr g := by
    conv_lhs => rw [he, aeval_sum2]
    refine gr_sum_le _ _ ?_ (fun u hu => (gr_term_le _ _ _ _ _).trans (hmax u hu))
    have := gr_nonneg f; have := gr_nonneg g; positivity
  linarith [hlt v hv]

lemma Formal.mem_adjoin {f g φ : P k} (h : Formal f g φ) (hlt : gr φ < gr g) :
    φ ∈ Algebra.adjoin k {f} := by
  obtain ⟨Φ, he, hle⟩ := h
  rw [he, aeval_sum2]
  refine Subalgebra.sum_mem _ (fun u hu => ?_)
  have h1 : u 1 = 0 := by
    by_contra h1
    have h1' : (1 : ℝ) ≤ u 1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
    have := hle u hu
    have h0 : (0 : ℝ) ≤ u 0 * gr f := mul_nonneg (Nat.cast_nonneg _) (gr_nonneg f)
    nlinarith [gr_nonneg g]
  rw [h1, pow_zero, mul_one]
  exact Subalgebra.mul_mem _ (C_mem _ _) (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)

lemma weight_single_pos (i : Fin 3) : 0 < weight (Finsupp.single i 1) := by
  fin_cases i <;> simp [weight]

lemma gr2_pos {f g : P k} (h : Indep2 f g) : 0 < gr2 f g := by
  obtain ⟨i, j, hij⟩ := h
  refine lt_of_lt_of_le ?_ (gr_bracket_le_gr2 f g i j)
  have e : bracket f g i j = X i * (X j * (pderiv i f * pderiv j g - pderiv j f * pderiv i g)) := by
    simp only [bracket, euler]; ring
  rw [e] at hij ⊢
  rw [gr_mul (left_ne_zero_of_mul hij) (right_ne_zero_of_mul hij), gr_X]
  linarith [weight_single_pos i,
      gr_nonneg (X j * (pderiv i f * pderiv j g - pderiv j f * pderiv i g))]

/-! ### Iterated derivatives and the top coefficient -/

lemma iter_monomial (u : Fin 2 →₀ ℕ) (a : k) (f g : P k) (m : ℕ) :
    g ^ m * aeval ![f, g] ((pderiv 1)^[m] (monomial u a)) =
      C (a * ((u 1).descFactorial m : k)) * (f ^ u 0 * g ^ u 1) := by
  have h : (pderiv 1)^[m] (monomial u a) =
      C (a * ((u 1).descFactorial m : k)) * X 0 ^ u 0 * X 1 ^ (u 1 - m) := by
    induction m with
    | zero =>
      rw [Function.iterate_zero, id, MvPolynomial.monomial_eq, Finsupp.prod_pow]
      simp [Fin.prod_univ_two, mul_assoc]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ]
      simp [Nat.sub_sub]
      ring
  rw [h]
  simp only [map_mul, map_pow, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hm : m ≤ u 1
  · conv_rhs => rw [← Nat.add_sub_cancel' hm, pow_add]
    simp only [Nat.add_sub_cancel' hm]
    ring
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hm)]

lemma iter_sum (Φ : MvPolynomial (Fin 2) k) (f g : P k) (m : ℕ) :
    g ^ m * aeval ![f, g] ((pderiv 1)^[m] Φ) =
      ∑ u ∈ Φ.support, C (Φ.coeff u * ((u 1).descFactorial m : k)) * (f ^ u 0 * g ^ u 1) := by
  have hs : ∀ (s : Finset (Fin 2 →₀ ℕ)) (t : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) k),
      (pderiv 1)^[m] (∑ u ∈ s, t u) = ∑ u ∈ s, (pderiv 1)^[m] (t u) := by
    intro s t
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sum]
  conv_lhs => rw [Φ.as_sum, hs, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u _ => iter_monomial _ _ _ _ _)

lemma coeff_top {f g : P k} (hf : f ≠ 0) (hg : g ≠ 0) (i j : ℕ) :
    (f ^ i * g ^ j).coeff (i • ex f + j • ex g) ≠ 0 := by
  have h : ex (f ^ i * g ^ j) = i • ex f + j • ex g := by
    simp only [ex]
    rw [ord.degree_mul (pow_ne_zero _ hf) (pow_ne_zero _ hg), ord.degree_pow, ord.degree_pow]
  rw [← h]
  exact mem_support_iff.mp (ex_mem_support (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hg)))

/-- A functional that kills the descending factorials of order `< n` kills every polynomial of
degree `< n`. -/
lemma sum_eval_eq_zero {ι : Type*} (s : Finset ι) (c : ι → k) (t : ι → ℕ) (n : ℕ)
    (h : ∀ r < n, ∑ i ∈ s, c i * ((t i).descFactorial r : k) = 0) :
    ∀ Q : Polynomial k, Q.degree < n → ∑ i ∈ s, c i * Q.eval (t i : k) = 0 := by
  induction n with
  | zero =>
    intro Q hQ
    have : Q = 0 := by
      rw [← Polynomial.degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.mp (by simpa using hQ)
    simp [this]
  | succ n ih =>
    intro Q hQ
    have hmon := monic_descPochhammer k n
    have hdeg : (descPochhammer k n).natDegree = n := descPochhammer_natDegree k n
    set R := Q - Polynomial.C (Q.coeff n) * descPochhammer k n with hR
    have hRd : R.degree < n := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro d hd
      rcases hd.eq_or_lt with rfl | hd
      · have : (descPochhammer k n).coeff n = 1 := by
          have := hmon.coeff_natDegree; rwa [hdeg] at this
        simp [hR, this]
      · have h1 : Q.coeff d = 0 := by
          rw [Polynomial.degree_lt_iff_coeff_zero] at hQ
          exact hQ d (by omega)
        have h2 : (descPochhammer k n).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hd)
        simp [hR, h1, h2]
    have h0 := ih (fun r hr => h r (by omega)) R hRd
    have h1 := h n (by omega)
    have h2 : ∑ i ∈ s, c i * Q.eval (t i : k) = ∑ i ∈ s, c i * R.eval (t i : k) +
        Q.coeff n * ∑ i ∈ s, c i * ((t i).descFactorial n : k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hR, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        descPochhammer_eval_eq_descFactorial]
      ring
    rw [h2, h0, h1]; simp

/-- The core of 3.2: the coprime relation between the degrees and a multiplicity witness.
Here `m` is an order of differentiation at which the cancellation has disappeared. -/
lemma core_3_2 [CharZero k] {f g φ : P k} (hf : 0 < gr f) (hg : 0 < gr g)
    (hφ : φ ∈ gen f g) (hc : ¬ Formal f g φ) :
    ∃ p q m : ℕ, ∃ Φ : MvPolynomial (Fin 2) k, 0 < p ∧ 0 < q ∧ p.Coprime q ∧
      p * gr g = q * gr f ∧ 1 ≤ m ∧ aeval ![f, g] Φ = φ ∧
      aeval ![f, g] ((pderiv 1)^[m] Φ) ≠ 0 ∧
      q * m * gr f ≤ gr (aeval ![f, g] ((pderiv 1)^[m] Φ)) + m * gr g := by
  classical
  have hf0 := ne_zero_of_gr_pos hf
  have hg0 := ne_zero_of_gr_pos hg
  obtain ⟨Φ, hΦ⟩ := mem_gen.mp hφ
  set wt : (Fin 2 →₀ ℕ) → ℝ := fun u => u 0 * gr f + u 1 * gr g with hwt
  obtain ⟨w, hw, hwlt⟩ : ∃ w ∈ Φ.support, gr φ < wt w := by
    by_contra hn; push Not at hn; exact hc ⟨Φ, hΦ.symm, hn⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image Φ.support wt ⟨w, hw⟩
  have hzlt : gr φ < wt z := hwlt.trans_le (hmax w hw)
  set J := Φ.support.filter (fun u => wt u = wt z) with hJ
  have hzJ : z ∈ J := by rw [hJ]; exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hJw : ∀ u ∈ J, wt u = wt z := fun u hu => (Finset.mem_filter.mp hu).2
  set E : Fin 3 →₀ ℕ := z 0 • ex f + z 1 • ex g with hE
  have hpe : ∀ u : Fin 2 →₀ ℕ, weight (u 0 • ex f + u 1 • ex g) = wt u := by
    intro u; rw [weight_add, weight_smul, weight_smul]; rfl
  have hJE : ∀ u ∈ J, u 0 • ex f + u 1 • ex g = E := fun u hu =>
    weight_injective (by rw [hpe, hE, hpe, hJw u hu])
  -- the coefficient at `E`
  set c : (Fin 2 →₀ ℕ) → k := fun u => Φ.coeff u * (f ^ u 0 * g ^ u 1).coeff E with hcdef
  have hcne : ∀ u ∈ J, c u ≠ 0 := by
    intro u hu
    refine mul_ne_zero (mem_support_iff.mp (Finset.mem_filter.mp hu).1) ?_
    rw [← hJE u hu]; exact coeff_top hf0 hg0 _ _
  have hS : ∀ m, (g ^ m * aeval ![f, g] ((pderiv 1)^[m] Φ)).coeff E =
      ∑ u ∈ J, c u * ((u 1).descFactorial m : k) := by
    intro m
    have hcs : ∀ (s : Finset (Fin 2 →₀ ℕ)) (t : (Fin 2 →₀ ℕ) → P k),
        (∑ u ∈ s, t u).coeff E = ∑ u ∈ s, (t u).coeff E := by
      intro s t
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    rw [iter_sum, hcs, hJ, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    split_ifs with h
    · rw [coeff_C_mul, hcdef]; ring
    · by_contra hne
      have h1 := (weight_le_gr (mem_support_iff.mpr hne)).trans (gr_term_le _ _ _ _ _)
      rw [hE, hpe] at h1
      exact h (le_antisymm (hmax u hu) h1)
  have hS0 : ∑ u ∈ J, c u * ((u 1).descFactorial 0 : k) = 0 := by
    rw [← hS 0]
    by_contra hne
    have h1 := weight_le_gr (mem_support_iff.mpr hne)
    rw [hE, hpe] at h1
    simp only [pow_zero, one_mul, Function.iterate_zero, id, hΦ] at h1
    linarith
  -- injectivity
  have hinj1 : ∀ u ∈ J, ∀ v ∈ J, u 1 = v 1 → u = v := by
    intro u hu v hv h
    have h1 : wt u = wt v := (hJw u hu).trans (hJw v hv).symm
    simp only [hwt, h] at h1
    have h2 : (u 0 : ℝ) = v 0 := mul_right_cancel₀ hf.ne' (add_right_cancel h1)
    ext i; fin_cases i
    · exact_mod_cast h2
    · exact h
  have hinj0 : ∀ u ∈ J, ∀ v ∈ J, u 0 = v 0 → u = v := by
    intro u hu v hv h
    have h1 : wt u = wt v := (hJw u hu).trans (hJw v hv).symm
    simp only [hwt, h] at h1
    have h2 : (u 1 : ℝ) = v 1 := mul_right_cancel₀ hg.ne' (add_left_cancel h1)
    ext i; fin_cases i
    · exact h
    · exact_mod_cast h2
  -- the order of differentiation
  obtain ⟨m, hmJ, hm⟩ : ∃ m < J.card, ∑ u ∈ J, c u * ((u 1).descFactorial m : k) ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := sum_eval_eq_zero J c (fun u => u 1) J.card hn
      (∏ v ∈ J.erase z, (Polynomial.X - Polynomial.C (v 1 : k))) (by
        rw [Polynomial.degree_prod]
        simp only [Polynomial.degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.card_erase_of_mem hzJ]
        exact_mod_cast Nat.sub_lt (Finset.card_pos.mpr ⟨z, hzJ⟩) one_pos)
    rw [Finset.sum_eq_single_of_mem z hzJ] at h1
    · refine (mul_ne_zero (hcne z hzJ) ?_) h1
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro v hv
      have hv' := Finset.mem_erase.mp hv
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [sub_ne_zero]
      intro h
      exact hv'.1 (hinj1 v hv'.2 z hzJ (by exact_mod_cast h.symm))
    · intro u hu hne
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hu⟩) (by simp),
        mul_zero]
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd hS0 hm
    · exact h
  -- the coprime relation
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ J, ∃ v ∈ J, u 1 < v 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_le_of_lt hm1 hmJ)
    rcases lt_trichotomy (x 1) (y 1) with h | h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact absurd (hinj1 x hx y hy h) hxy
    · exact ⟨y, hy, x, hx, h⟩
  have huvw : (u 0 : ℝ) * gr f + u 1 * gr g = v 0 * gr f + v 1 * gr g :=
    (hJw u hu).trans (hJw v hv).symm
  have huv' : (u 1 : ℝ) < v 1 := by exact_mod_cast huv
  have huv0 : v 0 < u 0 := by
    by_contra h
    have : (u 0 : ℝ) ≤ v 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  obtain ⟨I, hI⟩ := Nat.exists_eq_add_of_lt huv0
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_lt huv
  have hIK : ((I + 1 : ℕ) : ℝ) * gr f = ((K + 1 : ℕ) : ℝ) * gr g := by
    rw [hI, hK] at huvw; push_cast at huvw ⊢; linarith
  set d := Nat.gcd (K + 1) (I + 1) with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨p, hp⟩ : d ∣ K + 1 := Nat.gcd_dvd_left _ _
  obtain ⟨q, hq⟩ : d ∣ I + 1 := Nat.gcd_dvd_right _ _
  have hcop : p.Coprime q := by
    have := Nat.coprime_div_gcd_div_gcd (m := K + 1) (n := I + 1) hdpos
    rw [← hd, hp, hq, Nat.mul_div_cancel_left _ hdpos, Nat.mul_div_cancel_left _ hdpos] at this
    exact this
  have hppos : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hpq : (p : ℝ) * gr g = q * gr f := by
    rw [hp, hq] at hIK
    push_cast at hIK
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
    apply mul_left_cancel₀ hd'
    linarith
  -- congruence modulo `q`
  have hmod : ∀ x ∈ J, ∀ y ∈ J, x 0 % q = y 0 % q := by
    intro x hx y hy
    have h1 : (x 0 : ℝ) * gr f + x 1 * gr g = y 0 * gr f + y 1 * gr g :=
      (hJw x hx).trans (hJw y hy).symm
    have h2 : ((y 0 : ℝ) - x 0) * p = (x 1 - y 1) * q := by
      apply mul_right_cancel₀ hf.ne'
      linear_combination (-(p : ℝ)) * h1 + ((x 1 : ℝ) - y 1) * hpq
    have h3 : ((y 0 : ℤ) - x 0) * p = (x 1 - y 1) * q := by exact_mod_cast h2
    have h4 : (q : ℤ) ∣ (y 0 : ℤ) - x 0 :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right ⟨(x 1 : ℤ) - y 1,
          by rw [h3]; ring⟩
    exact (Nat.modEq_iff_dvd.mpr h4)
  obtain ⟨M, hMJ, hM⟩ := Finset.exists_max_image J (fun u => u 0) ⟨z, hzJ⟩
  have hcard : J.card ≤ M 0 / q + 1 := by
    rw [← Finset.card_range (M 0 / q + 1)]
    refine Finset.card_le_card_of_injOn (fun u => u 0 / q) ?_ ?_
    · intro x hx
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hM x hx))
    · intro x hx y hy hxy
      apply hinj0 x hx y hy
      rw [← Nat.div_add_mod (x 0) q, ← Nat.div_add_mod (y 0) q, hmod x hx y hy]
      simp only at hxy; rw [hxy]
  have hqm : q * m ≤ M 0 :=
    (Nat.mul_le_mul_left q (by omega : m ≤ M 0 / q)).trans (Nat.mul_div_le _ _)
  -- conclusion
  have hne : g ^ m * aeval ![f, g] ((pderiv 1)^[m] Φ) ≠ 0 := by
    intro h; apply hm; rw [← hS m, h]; simp
  have htop : wt z ≤ gr (g ^ m * aeval ![f, g] ((pderiv 1)^[m] Φ)) := by
    rw [← hpe z]; exact weight_le_gr (mem_support_iff.mpr (by rw [← hE, hS m]; exact hm))
  rw [gr_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), gr_pow] at htop
  refine ⟨p, q, m, Φ, hppos, hqpos, hcop, hpq, hm1, hΦ, right_ne_zero_of_mul hne, ?_⟩
  have h1 : (q : ℝ) * m ≤ M 0 := by exact_mod_cast hqm
  have h2 : (M 0 : ℝ) * gr f + M 1 * gr g = wt z := hJw M hMJ
  have h3 : (0 : ℝ) ≤ M 1 * gr g := mul_nonneg (Nat.cast_nonneg _) hg.le
  nlinarith

/-! ### The Shestakov–Umirbaev inequality -/

lemma chain_bound (x : ℕ → ℝ) (A B : ℝ) (m : ℕ) (h : ∀ j < m, x (j + 1) + A ≤ x j + B) :
    x m + m * A ≤ x 0 + m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h m (by omega)
    push_cast; linarith

lemma ne_zero_of_pderiv {f g : P k} (hfg : Indep2 f g) {Φ : MvPolynomial (Fin 2) k}
    (h : aeval ![f, g] (pderiv 1 Φ) ≠ 0) : aeval ![f, g] Φ ≠ 0 := by
  intro h0
  obtain ⟨i, j, hij⟩ := hfg
  have := bracket_chain Φ f g i j
  rw [h0] at this
  exact mul_ne_zero h hij (by rw [← this]; simp [bracket, euler])

lemma iterate_ne_zero {f g : P k} (hfg : Indep2 f g) {Φ : MvPolynomial (Fin 2) k} (m : ℕ)
    (h : aeval ![f, g] ((pderiv 1)^[m] Φ) ≠ 0) : ∀ j ≤ m, aeval ![f, g] ((pderiv 1)^[j] Φ) ≠ 0 := by
  induction m with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            exact h
  | succ m ih =>
    intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · exact h
    · rw [Function.iterate_succ_apply'] at h
      exact ih (ne_zero_of_pderiv hfg h) j (by omega)

/-- `deg (df ∧ dφ) ≥ deg ∂φ + deg (df ∧ dg)`. -/
lemma gr_pderiv_add_le {f g : P k} (hfg : Indep2 f g) {Φ : MvPolynomial (Fin 2) k}
    (h : aeval ![f, g] (pderiv 1 Φ) ≠ 0) :
    gr (aeval ![f, g] (pderiv 1 Φ)) + gr2 f g ≤ gr2 f (aeval ![f, g] Φ) := by
  have key (i j : Fin 3) (hij : bracket f g i j ≠ 0) :
      gr (aeval ![f, g] (pderiv 1 Φ)) + gr (bracket f g i j) ≤ gr2 f (aeval ![f, g] Φ) := by
    rw [← gr_mul h hij, ← bracket_chain]; exact gr_bracket_le_gr2 _ _ _ _
  obtain ⟨i₀, j₀, h₀⟩ := hfg
  have h1 : gr2 f g ≤ gr2 f (aeval ![f, g] Φ) - gr (aeval ![f, g] (pderiv 1 Φ)) := by
    refine gr2_le (fun i j => ?_)
    by_cases hij : bracket f g i j = 0
    · rw [hij, gr_zero]; linarith [key _ _ h₀, gr_nonneg (bracket f g i₀ j₀)]
    · linarith [key i j hij]
  linarith

theorem lemma_3_2 [CharZero k] {f g φ : P k} (hfg : Indep2 f g) (hφ : φ ∈ gen f g)
    (hc : ¬ Formal f g φ) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p.Coprime q ∧ p * gr g = q * gr f ∧
      q * gr f + gr2 f g ≤ gr φ + gr f + gr g ∧
      ∀ h, triple f g h ≠ 0 → gr (h + φ) < gr h →
        q * gr f + gr3 f g h ≤ gr (h + φ) + gr2 f h + gr g := by
  obtain ⟨p, q, m, Φ, hp, hq, hcop, hpq, hm, hΦ, hne, hW⟩ :=
    core_3_2 hfg.gr_pos_left hfg.gr_pos_right hφ hc
  have hnn := iterate_ne_zero hfg m hne
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨p, q, hp, hq, hcop, hpq, ?_, ?_⟩
  · have h1 := chain_bound (fun j => gr (aeval ![f, g] ((pderiv 1)^[j] Φ))) (gr2 f g) (gr f) m
      (fun j hj => by
        have h := hnn (j + 1) (by omega)
        simp only [Function.iterate_succ_apply'] at h ⊢
        linarith [gr_pderiv_add_le hfg h, gr2_le_add f (aeval ![f, g] ((pderiv 1)^[j] Φ))])
    simp only [Function.iterate_zero, id, hΦ] at h1
    by_contra hcon
    have h0 := gr_nonneg φ
    nlinarith
  · intro h ht _
    have ht' : triple f h g ≠ 0 := by
      have : triple f h g = -triple f g h := by simp only [triple, bracket]; ring
      rw [this]; exact neg_ne_zero.mpr ht
    have h3 : gr (triple f h g) = gr3 f g h := by
      have : triple f h g = -triple f g h := by simp only [triple, bracket]; ring
      rw [this, gr_neg, gr3]
    have h1 := chain_bound
      (fun j => gr (if j = 0 then h + φ else aeval ![f, g] ((pderiv 1)^[j] Φ)))
      (gr3 f g h) (gr2 f h) m (fun j hj => by
        have hn := hnn (j + 1) (by omega)
        simp only [Function.iterate_succ_apply', Nat.succ_ne_zero, ite_false] at hn ⊢
        rw [← h3, ← gr_mul hn ht']
        split_ifs with hj0
        · subst hj0
          have := gr3_le f h (h + φ)
          rw [gr3, ← hΦ, triple_chain] at this
          simpa [hΦ] using this
        · rw [← triple_chain']; exact gr3_le f h _)
    simp only [ite_true, ite_eq_right (show m ≠ 0 by omega)] at h1
    by_contra hcon
    have h0 := gr_nonneg (h + φ)
    nlinarith

lemma add_lt_mul_of_coprime {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : p.Coprime q) : p + q < p *
    q := by
  have : p ≠ q := by rintro rfl; rw [Nat.coprime_self] at hc; omega
  rcases lt_or_gt_of_ne this with h | h <;> nlinarith

theorem lemma_3_3_i [CharZero k] {f g φ : P k} (hfg : Indep2 f g) (hφ : φ ∈ gen f g)
    (hc : ¬ Formal f g φ) (h1 : ∀ l : ℕ, gr f ≠ l * gr g) (h2 : ∀ l : ℕ, gr g ≠ l * gr f) :
    gr2 f g < gr φ := by
  obtain ⟨p, q, hp, hq, hcop, hpq, hi, -⟩ := lemma_3_2 hfg hφ hc
  have hf := hfg.gr_pos_left
  have hp2 : 2 ≤ p := by
    by_contra h; obtain rfl : p = 1 := by omega
    exact h2 q (by simpa using hpq)
  have hq2 : 2 ≤ q := by
    by_contra h; obtain rfl : q = 1 := by omega
    exact h1 p (by simpa using hpq.symm)
  have h3 : (p : ℝ) + q < p * q := by exact_mod_cast add_lt_mul_of_coprime hp2 hq2 hcop
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h4 : 0 < p * (q * gr f - gr f - gr g) := by
    have : p * (q * gr f - gr f - gr g) = (p * q - p - q) * gr f := by
      linear_combination -hpq
    rw [this]; exact mul_pos (by linarith) hf
  have h5 := (mul_pos_iff_of_pos_left hp').mp h4
  linarith

theorem lemma_3_3_ii [CharZero k] {f g φ : P k} (hfg : Indep2 f g) (hφ : φ ∈ gen f g)
    (hc : ¬ Formal f g φ) (hlt : gr f < gr g) (hle : gr φ ≤ gr g)
    (h2 : ∀ l : ℕ, gr g ≠ l * gr f) :
    ∃ q : ℕ, Odd q ∧ 3 ≤ q ∧ 2 * gr g = q * gr f ∧
      (q - 2) * (gr f / 2) + gr2 f g ≤ gr φ ∧ q * (gr f / 2) + gr2 f g ≤ gr2 φ f ∧
      (gr φ ≤ gr f → q = 3) := by
  obtain ⟨p, q, m, Φ, hp, hq, hcop, hpq, hm, hΦ, hne, hW⟩ :=
    core_3_2 hfg.gr_pos_left hfg.gr_pos_right hφ hc
  have hf := hfg.gr_pos_left
  have hg := hfg.gr_pos_right
  have hη := gr2_nonneg f g
  have hnn := iterate_ne_zero hfg m hne
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hch (x : ℕ) (n : ℕ) (hx : x + n = m) :=
    chain_bound (fun j => gr (aeval ![f, g] ((pderiv 1)^[x + j] Φ))) (gr2 f g) (gr f) n
      (fun j hj => by
        have h := hnn (x + j + 1) (by omega)
        simp only [← add_assoc, Function.iterate_succ_apply'] at h ⊢
        linarith [gr_pderiv_add_le hfg h, gr2_le_add f (aeval ![f, g] ((pderiv 1)^[x + j] Φ))])
  have hi : q * gr f + gr2 f g ≤ gr φ + gr f + gr g := by
    have h1 := hch 0 m (by omega)
    simp only [Nat.zero_add, Function.iterate_zero, id, hΦ] at h1
    by_contra hcon
    have h0 := gr_nonneg φ
    nlinarith
  have hp1 : p ≠ 1 := by rintro rfl; exact h2 q (by simpa using hpq)
  have hpltq : p < q := by
    by_contra h
    have h' : (q : ℝ) ≤ p := by exact_mod_cast not_lt.mp h
    have : (0 : ℝ) < p := by exact_mod_cast hp
    nlinarith
  have hp2 : p = 2 := by
    by_contra hpne
    have hp3 : 3 ≤ p := by omega
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hpq' : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpltq
    have h3 : q * gr f ≤ gr f + 2 * gr g := by linarith
    have h4 : (p : ℝ) * (q * gr f) ≤ p * (gr f + 2 * gr g) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : ((p : ℝ) * q) * gr f ≤ (p + 2 * q) * gr f := by nlinarith
    have h6 := le_of_mul_le_mul_right h5 hf
    nlinarith
  subst hp2
  push_cast at hpq
  have hqodd : Odd q := Nat.coprime_two_left.mp hcop
  have hq3 : 3 ≤ q := by omega
  refine ⟨q, hqodd, hq3, hpq, by linarith, ?_, ?_⟩
  · have h1 := hch 1 (m - 1) (by omega)
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by push_cast [Nat.cast_sub hm]; ring
    have e1 : 1 + (m - 1) = m := by omega
    simp only [e1, Nat.add_zero, Function.iterate_one, hm1] at h1
    have h3 := gr_pderiv_add_le hfg (Φ := Φ) (by simpa using hnn 1 hm)
    rw [hΦ, gr2_symm φ f] at h3
    have h4 : gr g ≤ gr (aeval ![f, g] (pderiv 1 Φ)) := by nlinarith
    linarith
  · intro hle'
    have h1 : (q : ℝ) * gr f ≤ 4 * gr f := by linarith
    have h2 : (q : ℝ) ≤ 4 := le_of_mul_le_mul_right h1 hf
    have h3 : q ≤ 4 := by exact_mod_cast h2
    obtain ⟨t, rfl⟩ := hqodd
    omega

/-! ### Lemma 3.4 -/

lemma gr_euler_eq [CharZero k] {f : P k} (hf : f ≠ 0) {i : Fin 3} (h : ex f i ≠ 0) :
    gr (euler i f) = gr f :=
  le_antisymm (gr_euler_le i f) (weight_le_gr (mem_support_iff.mpr (by
    rw [coeff_euler]
    exact mul_ne_zero (by exact_mod_cast h) (mem_support_iff.mp (ex_mem_support hf)))))

lemma gr_euler_lt {f : P k} (hf : 0 < gr f) {i : Fin 3} (h : ex f i = 0) :
    gr (euler i f) < gr f := by
  by_cases h0 : euler i f = 0
  · rwa [h0, gr_zero]
  refine lt_of_le_of_ne (gr_euler_le i f) (fun he => ?_)
  have h1 := mem_support_iff.mp (ex_mem_support h0)
  rw [gr_eq_iff.mp he, coeff_euler, h] at h1
  simp at h1

lemma common_support [CharZero k] {f g : P k} (hf : 0 < gr f) (hg : 0 < gr g)
    (h : gr2 f g < gr f + gr g) {i : Fin 3} (hi : ex f i ≠ 0) : ex g i ≠ 0 := by
  intro hgi
  obtain ⟨j, hj⟩ : ∃ j, ex g j ≠ 0 := by
    by_contra hn; push Not at hn
    have : ex g = 0 := by ext j; simpa using hn j
    simp [gr, this] at hg
  have h1 := gr_euler_eq (ne_zero_of_gr_pos hf) hi
  have h2 := gr_euler_eq (ne_zero_of_gr_pos hg) hj
  have h3 := gr_euler_lt hg hgi
  have h4 := gr_euler_le j f
  have h5 : gr (euler i f * euler j g) = gr f + gr g := by
    rw [gr_mul (ne_zero_of_gr_pos (by rwa [h1])) (ne_zero_of_gr_pos (by rwa [h2])), h1, h2]
  have h6 : gr (bracket f g i j) = gr f + gr g := by
    rw [bracket, gr_sub_of_lt, h5]
    rw [h5]; linarith [gr_mul_le (euler j f) (euler i g)]
  linarith [gr_bracket_le_gr2 f g i j]

/-- 3.4 for the differentials of three polynomials. Applied to the three choices of `f`, it
says that the maximum is attained at least twice. -/
theorem lemma_3_4 [CharZero k] {f g h : P k} (hfg : Indep2 f g) (hfh : Indep2 f h)
    (hgh : Indep2 g h) :
    gr f + gr2 g h ≤ max (gr g + gr2 f h) (gr h + gr2 f g) := by
  have hf := hfg.gr_pos_left
  have hg := hfg.gr_pos_right
  have hh := hfh.gr_pos_right
  have h0 := gr2_le_add g h
  by_cases h1 : gr f + gr h ≤ gr2 f h
  · exact le_max_of_le_left (by linarith)
  by_cases h2 : gr f + gr g ≤ gr2 f g
  · exact le_max_of_le_right (by linarith)
  push Not at h1 h2
  obtain ⟨i, hi⟩ : ∃ i, ex f i ≠ 0 := by
    by_contra hn; push Not at hn
    have : ex f = 0 := by ext j; simpa using hn j
    simp [gr, this] at hf
  have hgi := common_support hf hg h2 hi
  have e1 := gr_euler_eq (ne_zero_of_gr_pos hf) hi
  have e2 := gr_euler_eq (ne_zero_of_gr_pos hg) hgi
  have n1 : euler i f ≠ 0 := ne_zero_of_gr_pos (by rwa [e1])
  have n2 : euler i g ≠ 0 := ne_zero_of_gr_pos (by rwa [e2])
  set M := max (gr g + gr2 f h) (gr h + gr2 f g) with hM
  -- components that contain `i`
  have key (j : Fin 3) (hj : bracket g h i j ≠ 0) : gr f + gr (bracket g h i j) ≤ M := by
    rw [← e1, ← gr_mul n1 hj]
    have e : euler i f * bracket g h i j =
        euler i g * bracket f h i j - euler i h * bracket f g i j := by
      simp only [bracket]; ring
    rw [e]
    refine (gr_sub_le _ _).trans (max_le_max ?_ ?_)
    · exact (gr_mul_le _ _).trans (add_le_add (gr_euler_le _ _) (gr_bracket_le_gr2 _ _ _ _))
    · exact (gr_mul_le _ _).trans (add_le_add (gr_euler_le _ _) (gr_bracket_le_gr2 _ _ _ _))
  -- the others reduce to them
  have key2 (j l : Fin 3) (hjl : bracket g h j l ≠ 0) : gr f + gr (bracket g h j l) ≤ M := by
    have e : euler i g * bracket g h j l =
        euler j g * bracket g h i l - euler l g * bracket g h i j := by
      simp only [bracket]; ring
    have hn : euler i g * bracket g h j l ≠ 0 := mul_ne_zero n2 hjl
    have hq : gr g + gr (bracket g h j l) = gr (euler i g * bracket g h j l) := by
      rw [gr_mul n2 hjl, e2]
    by_cases ha : bracket g h i l = 0
    · by_cases hb : bracket g h i j = 0
      · exact absurd (by rw [e, ha, hb]; simp) hn
      · rw [e, ha, mul_zero, zero_sub, gr_neg] at hq
        linarith [key j hb, gr_mul_le (euler l g) (bracket g h i j), gr_euler_le l g]
    · by_cases hb : bracket g h i j = 0
      · rw [e, hb, mul_zero, sub_zero] at hq
        linarith [key l ha, gr_mul_le (euler j g) (bracket g h i l), gr_euler_le j g]
      · rw [e] at hq
        have h3 := gr_sub_le (euler j g * bracket g h i l) (euler l g * bracket g h i j)
        rcases le_max_iff.mp h3 with h3 | h3
        · linarith [key l ha, gr_mul_le (euler j g) (bracket g h i l), gr_euler_le j g]
        · linarith [key j hb, gr_mul_le (euler l g) (bracket g h i j), gr_euler_le l g]
  obtain ⟨a, b, hab⟩ := hgh
  have : gr2 g h ≤ M - gr f := by
    refine gr2_le (fun j l => ?_)
    by_cases hjl : bracket g h j l = 0
    · rw [hjl, gr_zero]; linarith [key2 a b hab, gr_nonneg (bracket g h a b)]
    · linarith [key2 j l hjl]
  linarith

/-! ### The bound behind (5.11) -/

theorem quadratic_bound [CharZero k] {f g h : P k} {a c e e' : k} (ha : a ≠ 0) (hh : 0 < gr h)
    (hb : triple f g h ≠ 0) :
    gr h + gr3 f g h ≤ gr2 f g + gr (f + C a * h ^ 2 + C c * h + C e * g + C e') := by
  have h2 : (C (2 * a) : P k) = 2 * C a := by rw [map_mul, map_ofNat]
  have hlin : gr (C (2 * a) * h + C c) = gr h := by
    rw [gr_add_of_lt, gr_C_mul (by simpa using ha)]
    rwa [gr_C, gr_C_mul (by simpa using ha)]
  have hE (i : Fin 3) : euler i (f + C a * h ^ 2 + C c * h + C e * g + C e') =
      euler i f + (C (2 * a) * h + C c) * euler i h + C e * euler i g := by
    rw [h2]; simp only [euler_add, euler_mul, euler_C, pow_two]; ring
  have ht : triple f g (f + C a * h ^ 2 + C c * h + C e * g + C e') =
      (C (2 * a) * h + C c) * triple f g h := by
    simp only [triple, bracket, hE]; ring
  have h1 := gr3_le f g (f + C a * h ^ 2 + C c * h + C e * g + C e')
  rw [gr3, ht, gr_mul (ne_zero_of_gr_pos (by rwa [hlin])) hb, hlin] at h1
  rw [gr3]; linarith

end NagataWild
