/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.SUProperties

/-!
# The Nagata automorphism admits no reduction

Kuroda's Corollary 2.2: the degrees of the Nagata automorphism exclude elementary and quasi
Shestakov–Umirbaev reductions. Only P1 and P3 are used, in `nagata_not_admitsQSU`.
-/

@[expose] public noncomputable section

open MvPolynomial Nagata
namespace NagataWild
variable {k : Type*} [Field k]

/-! ### The degrees of the Nagata automorphism -/

lemma weight_literal (a b c : ℕ) :
    weight (Finsupp.equivFunOnFinite.symm ![a, b, c]) = a * √2 + b + c * √3 := by
  simp [weight]

lemma gr_X0 : gr (X 0 : P k) = √2 := by rw [gr_X]; simp [weight]
lemma gr_X1 : gr (X 1 : P k) = 1 := by rw [gr_X]; simp [weight]
lemma gr_X2 : gr (X 2 : P k) = √3 := by rw [gr_X]; simp [weight]

lemma sqrt_bounds : (1.4 : ℝ) < √2 ∧ √2 < 1.5 ∧ (1.7 : ℝ) < √3 ∧ √3 < 1.8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma gr_delta : gr (delta k) = √2 + √3 := by
  obtain ⟨h1, _, h3, _⟩ := sqrt_bounds
  have h : gr (X 0 * X 2 : P k) = √2 + √3 := by
    rw [gr_mul (X_ne_zero _) (X_ne_zero _), gr_X0, gr_X2]
  rw [delta, gr_add_of_lt, h]
  rw [h, gr_pow, gr_X1]; push_cast; linarith

lemma delta_ne : delta k ≠ 0 := by
  apply ne_zero_of_gr_pos; rw [gr_delta]
  obtain ⟨h1, _, h3, _⟩ := sqrt_bounds; linarith

lemma coords_nagata : coords (nagata k) = forward k := by
  funext i; simp [coords, nagata]

lemma gr_nagata_2 : gr (forward k 2) = √3 := by simp [forward, gr_X2]

lemma gr_nagata_1 : gr (forward k 1) = √2 + 2 * √3 := by
  obtain ⟨h1, _, h3, _⟩ := sqrt_bounds
  have h : gr (X 2 * delta k) = √2 + 2 * √3 := by
    rw [gr_mul (X_ne_zero _) delta_ne, gr_X2, gr_delta]; ring
  have : forward k 1 = X 1 + X 2 * delta k := rfl
  rw [this, gr_add_of_lt', h]
  rw [h, gr_X1]; linarith

lemma gr_nagata_0 : gr (forward k 0) = 2 * √2 + 3 * √3 := by
  obtain ⟨h1, h2, h3, h4⟩ := sqrt_bounds
  have h : gr (X 2 * delta k ^ 2) = 2 * √2 + 3 * √3 := by
    rw [gr_mul (X_ne_zero _) (pow_ne_zero _ delta_ne), gr_X2, gr_pow, gr_delta]
    push_cast; ring
  have hb : gr (X 0 - 2 * X 1 * delta k) < 2 * √2 + 3 * √3 := by
    refine (gr_sub_le _ _).trans_lt (max_lt (by rw [gr_X0]; linarith) ?_)
    rw [show (2 * X 1 * delta k : P k) = C 2 * (X 1 * delta k) by rw [map_ofNat]; ring]
    refine (gr_C_mul_le _ _).trans_lt ?_
    rw [gr_mul (X_ne_zero _) delta_ne, gr_X1, gr_delta]; linarith
  have : forward k 0 = X 0 - 2 * X 1 * delta k - X 2 * delta k ^ 2 := rfl
  rw [this, sub_eq_add_neg, gr_add_of_lt', gr_neg, h]
  rw [gr_neg, h]; exact hb

/-- The integers `a`, `b` are determined by `a√2 + b√3`. -/
lemma coeffs_eq {a b a' b' : ℕ} (h : (a : ℝ) * √2 + b * √3 = a' * √2 + b' * √3) :
    a = a' ∧ b = b' := by
  have := int_independent ((a : ℤ) - a') 0 ((b : ℤ) - b') (by push_cast; linarith)
  omega

theorem weightSum_lt_nagata (k : Type*) [Field k] : weightSum < grT (coords (nagata k)) := by
  obtain ⟨h1, _, h3, _⟩ := sqrt_bounds
  rw [coords_nagata, grT, gr_nagata_0, gr_nagata_1, gr_nagata_2, weightSum]; linarith

/-! ### No elementary reduction -/

/-- If the monomials in `f, g` have distinct degrees, every degree in `k[f, g]` is that of a
monomial. -/
lemma gr_gen_of_injective {f g q : P k}
    (hinj : ∀ a b a' b' : ℕ, (a : ℝ) * gr f + b * gr g = a' * gr f + b' * gr g → a = a' ∧ b = b')
    (hf : f ≠ 0) (hg : g ≠ 0) (hq : q ∈ gen f g) (h0 : q ≠ 0) :
    ∃ a b : ℕ, gr q = a * gr f + b * gr g := by
  classical
  obtain ⟨Φ, rfl⟩ := mem_gen.mp hq
  have hne : Φ.support.Nonempty := by
    rw [support_nonempty]; rintro rfl; simp at h0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image Φ.support
    (fun u => (u 0 : ℝ) * gr f + u 1 * gr g) hne
  have hmon : ∀ u ∈ Φ.support, gr (aeval ![f, g] (monomial u (Φ.coeff u))) =
      u 0 * gr f + u 1 * gr g := by
    intro u hu
    rw [aeval_monomial, Finsupp.prod_pow]
    simp only [Fin.prod_univ_two, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [gr_C_mul (mem_support_iff.mp hu), gr_mul (pow_ne_zero _ hf) (pow_ne_zero _ hg),
      gr_pow, gr_pow]
  have hlt : ∀ u ∈ Φ.support.erase m, (u 0 : ℝ) * gr f + u 1 * gr g < m 0 * gr f + m 1 * gr g := by
    intro u hu
    obtain ⟨hum, hu⟩ := Finset.mem_erase.mp hu
    refine lt_of_le_of_ne (hmax u hu) fun he => hum ?_
    obtain ⟨e0, e1⟩ := hinj _ _ _ _ he
    ext i; fin_cases i <;> assumption
  refine ⟨m 0, m 1, ?_⟩
  have hs : aeval ![f, g] Φ = aeval ![f, g] (monomial m (Φ.coeff m)) +
      ∑ u ∈ Φ.support.erase m, aeval ![f, g] (monomial u (Φ.coeff u)) := by
    conv_lhs => rw [Φ.as_sum, map_sum]
    exact (Finset.add_sum_erase _ (fun u => aeval ![f, g] (monomial u (Φ.coeff u))) hm).symm
  by_cases he : (Φ.support.erase m).Nonempty
  · obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image (Φ.support.erase m)
      (fun u => (u 0 : ℝ) * gr f + u 1 * gr g) he
    rw [hs, gr_add_of_lt, hmon m hm]
    rw [hmon m hm]
    refine lt_of_le_of_lt (gr_sum_le _ _ ?_ fun u hu => ?_) (hlt n hn)
    · have := gr_nonneg f; have := gr_nonneg g; positivity
    · rw [hmon u (Finset.mem_of_mem_erase hu)]; exact hnmax u hu
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [hs, he, Finset.sum_empty, add_zero, hmon m hm]

theorem nagata_not_admitsElem (k : Type*) [Field k] : ¬ AdmitsElem (coords (nagata k)) := by
  rintro ⟨i, _, q, hq, rfl, hlt⟩
  rw [coords_nagata] at hq hlt
  rw [Function.update_self] at hlt
  have hgq := gr_eq_of_drop hlt
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [add_zero] at hlt; exact lt_irrefl _ hlt
  obtain ⟨h1, _, h3, _⟩ := sqrt_bounds
  have n0 : forward k 0 ≠ 0 := ne_zero_of_gr_pos (by rw [gr_nagata_0]; linarith)
  have n1 : forward k 1 ≠ 0 := ne_zero_of_gr_pos (by rw [gr_nagata_1]; linarith)
  have n2 : forward k 2 ≠ 0 := ne_zero_of_gr_pos (by rw [gr_nagata_2]; linarith)
  fin_cases i
  · change q ∈ others _ 0 at hq
    change gr q = gr (forward k 0) at hgq
    rw [others_0] at hq
    obtain ⟨a, b, h⟩ := gr_gen_of_injective (by
      intro a b a' b' h
      rw [gr_nagata_1, gr_nagata_2] at h
      have := coeffs_eq (a := a) (b := 2 * a + b) (a' := a') (b' := 2 * a' + b')
        (by push_cast; linarith)
      omega) n1 n2 hq hq0
    rw [hgq, gr_nagata_0, gr_nagata_1, gr_nagata_2] at h
    have := coeffs_eq (a := 2) (b := 3) (a' := a) (b' := 2 * a + b) (by push_cast; linarith)
    omega
  · change q ∈ others _ 1 at hq
    change gr q = gr (forward k 1) at hgq
    rw [others_1] at hq
    obtain ⟨a, b, h⟩ := gr_gen_of_injective (by
      intro a b a' b' h
      rw [gr_nagata_0, gr_nagata_2] at h
      have := coeffs_eq (a := 2 * a) (b := 3 * a + b) (a' := 2 * a') (b' := 3 * a' + b')
        (by push_cast; linarith)
      omega) n0 n2 hq hq0
    rw [hgq, gr_nagata_0, gr_nagata_1, gr_nagata_2] at h
    have := coeffs_eq (a := 1) (b := 2) (a' := 2 * a) (b' := 3 * a + b) (by push_cast; linarith)
    omega
  · change q ∈ others _ 2 at hq
    change gr q = gr (forward k 2) at hgq
    rw [others_2] at hq
    obtain ⟨a, b, h⟩ := gr_gen_of_injective (by
      intro a b a' b' h
      rw [gr_nagata_0, gr_nagata_1] at h
      have := coeffs_eq (a := 2 * a + b) (b := 3 * a + 2 * b) (a' := 2 * a' + b')
        (b' := 3 * a' + 2 * b') (by push_cast; linarith)
      omega) n0 n1 hq hq0
    rw [hgq, gr_nagata_0, gr_nagata_1, gr_nagata_2] at h
    have := coeffs_eq (a := 0) (b := 1) (a' := 2 * a + b) (b' := 3 * a + 2 * b)
      (by push_cast; linarith)
    omega

/-! ### No quasi Shestakov–Umirbaev reduction -/

/-- From P1 and P3: `2 gr G₀ = s gr F_σ(1)` with `s` odd is impossible, because no degree of the
Nagata automorphism has both coordinates even. -/
theorem nagata_not_admitsQSU_of (k : Type*) [Field k]
    (p1 : ∀ {F G : Fin 3 → P k}, QuasiSU F G → ∃ s : ℕ, Odd s ∧ 2 * gr (G 0) = s * gr (G 1))
    (p3 : ∀ {F G : Fin 3 → P k}, QuasiSU F G → gr (F 1) = gr (G 1)) :
    ¬ AdmitsQSU (coords (nagata k)) := by
  rintro ⟨σ, G, h⟩
  obtain ⟨s, ⟨t, ht⟩, hs⟩ := p1 h
  rw [← p3 h, Function.comp, coords_nagata] at hs
  have hp : 2 • ex (G 0) = s • ex (forward k (σ 1)) := by
    apply weight_injective; rw [weight_smul, weight_smul]; exact_mod_cast hs
  have e0 := DFunLike.congr_fun hp 0
  have e2 := DFunLike.congr_fun hp 2
  simp only [smul_apply, smul_eq_mul] at e0 e2
  -- if `s c = 2 m` with `s` odd, then `c` is even
  have parity : ∀ m c : ℕ, 2 * m = s * c → Even c := by
    intro m c h
    have : Even (s * c) := ⟨m, by omega⟩
    rcases Nat.even_mul.mp this with h | h
    · exact absurd h (by rw [Nat.not_even_iff_odd]; exact ⟨t, ht⟩)
    · exact h
  have p0 := parity _ _ e0
  have p2 := parity _ _ e2
  have key : ∀ (f : P k) (a b : ℕ), gr f = a * √2 + b * √3 → ex f 0 = a ∧ ex f 2 = b := by
    intro f a b hf
    have : ex f = Finsupp.equivFunOnFinite.symm ![a, 0, b] := by
      apply weight_injective; rw [weight_literal]; change gr f = _; rw [hf]; push_cast; ring
    rw [this]; simp
  generalize σ 1 = i at p0 p2
  fin_cases i
  · have := (key (forward k 0) 2 3 (by rw [gr_nagata_0]; push_cast; ring)).2
    change Even (ex (forward k 0) 2) at p2
    rw [this] at p2; exact absurd p2 (by decide)
  · have := (key (forward k 1) 1 2 (by rw [gr_nagata_1]; push_cast; ring)).1
    change Even (ex (forward k 1) 0) at p0
    rw [this] at p0; exact absurd p0 (by decide)
  · have := (key (forward k 2) 0 1 (by rw [gr_nagata_2]; push_cast; ring)).2
    change Even (ex (forward k 2) 2) at p2
    rw [this] at p2; exact absurd p2 (by decide)

theorem nagata_not_admitsQSU (k : Type*) [Field k] [CharZero k] : ¬ AdmitsQSU (coords (nagata k)) :=
  nagata_not_admitsQSU_of k (fun h => p1 h) (fun h => p3 h)

end NagataWild
