/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.MakarLimanov

/-!
# The exponent `n` is an invariant of the surface `xⁿ y = P(z)`
-/

public section

open Polynomial

namespace DanielewskiSurfaces

variable {P Q : ℂ[X]} {n : ℕ}

theorem not_iso_one (hP : P.natDegree ≠ 0) (hQ : 2 ≤ Q.natDegree) (hn : 2 ≤ n)
    (φ : Coord P 1 ≃ₐ[ℂ] Coord Q n) : False := by
  have h1 := map_mem_makarLimanov φ.symm (gx_mem_makarLimanov hQ hn)
  rw [makarLimanov_one_eq hP] at h1
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 h1
  obtain ⟨e, he⟩ := exists_root (P := Q) (by omega)
  have h2 := congrArg φ hc
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes] at h2
  have h3 := congrArg (atRoot Q n e he) h2
  rw [atRoot_gx, AlgHom.commutes] at h3
  exact X_ne_C _ h3.symm

theorem not_iso_of_lt (hP : 2 ≤ P.natDegree) (hQ : 2 ≤ Q.natDegree) (hs : Q.Separable) {m : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) (φ : Coord P m ≃ₐ[ℂ] Coord Q n) : False := by
  have hn : 2 ≤ n := by omega
  have := coord_isDomain hs.ne_zero n
  have hinj := aeval_gx_injective (P := Q) (n := n) (by omega)
  have hxn : gx Q n ^ n ≠ 0 := pow_ne_zero _ gx_ne_zero
  -- `φ x = p(x)` with `p` of degree 1
  obtain ⟨p', hp'⟩ := ker_der (by omega)
    (map_mem_makarLimanov φ.symm (gx_mem_makarLimanov hQ hn) _ der_locallyNilpotent)
  obtain ⟨p, hp⟩ := ker_der (by omega)
    (map_mem_makarLimanov φ (gx_mem_makarLimanov hP hm) _ der_locallyNilpotent)
  have hdeg : p.natDegree = 1 := by
    have h1 : p'.comp p = X := by
      apply hinj
      change aeval (gx Q n) (p'.comp p) = aeval (gx Q n) X
      rw [aeval_comp, ← hp, Polynomial.aeval_algHom_apply φ, ← hp', aeval_X,
        AlgEquiv.apply_symm_apply]
    have h2 := congrArg natDegree h1
    rw [natDegree_comp, natDegree_X] at h2
    exact Nat.eq_one_of_mul_eq_one_left h2
  -- the transported derivation `E` is `w • der Q n`
  obtain ⟨E, hEdef⟩ : ∃ E, E = conj φ (der P m) := ⟨_, rfl⟩
  have hE : LocallyNilpotent E := hEdef ▸ conj_locallyNilpotent φ der_locallyNilpotent
  have hEx : E (gx Q n) = 0 := apply_gx hQ hn hE
  have hr := der_rel E
  rw [hEx, mul_zero, mul_zero, add_zero] at hr
  obtain ⟨w, hw⟩ : ∃ w, E (gz Q n) = gx Q n ^ n * w := by
    obtain ⟨u, v, huv⟩ := hs
    have h1 := congrArg (aeval (gz Q n)) huv
    simp only [map_add, map_mul, map_one] at h1
    refine ⟨aeval (gz Q n) u * gy Q n * E (gz Q n) + aeval (gz Q n) v * E (gy Q n), ?_⟩
    linear_combination (-aeval (gz Q n) v) * hr - aeval (gz Q n) u * E (gz Q n) * rel Q n
      - E (gz Q n) * h1
  have hEw : E = w • der Q n := by
    apply der_ext
    · simp [hEx]
    · apply mul_left_cancel₀ hxn
      rw [hr, hw, smul_apply, der_gy, smul_eq_mul]; ring
    · rw [hw, smul_apply, der_gz, smul_eq_mul, mul_comm]
  have hEa : w * der Q n (φ (gz P m)) = aeval (gx Q n) (p ^ m) := by
    have : E (φ (gz P m)) = w * der Q n (φ (gz P m)) := by rw [hEw]; rfl
    rw [← this, hEdef, conj_apply, φ.symm_apply_apply, der_gz, map_pow, hp, map_pow]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at hdeg)
  have hne : w * der Q n (φ (gz P m)) ≠ 0 := by
    rw [hEa]
    exact fun h => hp0 (hinj (by simpa using h))
  have hker := ker_of_mul hE (by rw [hEa]; exact apply_aeval hEx _) hne
  have hk : ∀ a, E a = 0 → der Q n a = 0 := fun a h => by
    rw [hEw, smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (left_ne_zero_of_mul hne)
  obtain ⟨r, hr'⟩ := ker_der (by omega) (hk _ hker.1)
  obtain ⟨q, hq⟩ := ker_der (by omega) (hk _ hker.2)
  obtain ⟨s, hs'⟩ : ∃ s : ℂ[X],
      gx Q n ^ n * φ (gz P m) - gz Q n * der Q n (φ (gz P m)) = aeval (gx Q n) s := by
    apply ker_der (by omega)
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, der_gx_pow, hk _ hker.2, der_gz]
    simp only [smul_eq_mul]; ring
  rw [hq] at hs'
  -- two roots of `Q` show that `Xⁿ` divides `q`
  obtain ⟨e₁, e₂, he, he₁, he₂⟩ : ∃ e₁ e₂, e₁ ≠ e₂ ∧ Q.eval e₁ = 0 ∧ Q.eval e₂ = 0 := by
    have hc : 1 < Q.roots.toFinset.card := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
    exact ⟨a, b, hab, (mem_roots'.1 (Multiset.mem_toFinset.1 ha)).2,
      (mem_roots'.1 (Multiset.mem_toFinset.1 hb)).2⟩
  have h1 := congrArg (atRoot Q n e₁ he₁) hs'
  have h2 := congrArg (atRoot Q n e₂ he₂) hs'
  simp only [map_sub, map_mul, map_pow, atRoot_gx, atRoot_gz, atRoot_aeval] at h1 h2
  have hdq : (X : ℂ[X]) ^ n ∣ q := by
    refine ⟨algebraMap ℂ _ (e₁ - e₂)⁻¹ *
      (atRoot Q n e₁ he₁ (φ (gz P m)) - atRoot Q n e₂ he₂ (φ (gz P m))), ?_⟩
    have h3 : algebraMap ℂ ℂ[X] (e₁ - e₂)⁻¹ *
        (algebraMap ℂ ℂ[X] e₁ - algebraMap ℂ ℂ[X] e₂) = 1 := by
      rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 he), map_one]
    linear_combination algebraMap ℂ ℂ[X] (e₁ - e₂)⁻¹ * (h2 - h1) - q * h3
  have hrq : r * q = p ^ m := by
    apply hinj
    rw [map_mul, ← hr', ← hq, hEa]
  have h5 := natDegree_le_of_dvd (hdq.trans (Dvd.intro_left r hrq)) hp0
  rw [natDegree_X_pow, natDegree_pow, hdeg] at h5
  omega

theorem exponent_unique (hP : 2 ≤ P.natDegree) (hPs : P.Separable) (hQ : 2 ≤ Q.natDegree)
    (hQs : Q.Separable) {m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (φ : Coord P m ≃ₐ[ℂ] Coord Q n) :
    m = n := by
  rcases lt_trichotomy m n with h | h | h
  · rcases hm.eq_or_lt with rfl | hm
    · exact (not_iso_one (by omega) hQ h φ).elim
    · exact (not_iso_of_lt hP hQ hQs hm h φ).elim
  · exact h
  · rcases hn.eq_or_lt with rfl | hn
    · exact (not_iso_one (by omega) hP h φ.symm).elim
    · exact (not_iso_of_lt hQ hP hPs hn h φ.symm).elim

end DanielewskiSurfaces
