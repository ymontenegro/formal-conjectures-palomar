/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import DanielewskiSurfaces.Degree
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of `Coord P n` and the homogeneous parts of a derivation

The equation `xⁿ y = P(z)` is homogeneous for `deg x = 1`, `deg y = -n`, `deg z = 0`.
-/

@[expose] public section

open DirectSum Polynomial


namespace DanielewskiSurfaces

variable {P : ℂ[X]} {n : ℕ}

/-- The part of degree `j` is spanned by the monomials `xᵃ yᵇ zᶜ` with `a - n b = j`. -/
noncomputable def Gr (P : ℂ[X]) (n : ℕ) (j : ℤ) : Submodule ℂ (Coord P n) :=
  Submodule.span ℂ {m | ∃ a b c : ℕ, (a : ℤ) - n * b = j ∧ m = gx P n ^ a * gy P n ^ b * gz P n ^ c}

theorem mono_mem (a b c : ℕ) {j : ℤ} (h : (a : ℤ) - n * b = j) :
    gx P n ^ a * gy P n ^ b * gz P n ^ c ∈ Gr P n j :=
  Submodule.subset_span ⟨a, b, c, h, rfl⟩

theorem gx_mem : gx P n ∈ Gr P n 1 := by
  simpa using mono_mem (P := P) (n := n) 1 0 0 (j := 1) (by simp)
theorem gy_mem : gy P n ∈ Gr P n (-n) := by
  simpa using mono_mem (P := P) (n := n) 0 1 0 (j := -n) (by simp)
theorem gz_mem : gz P n ∈ Gr P n 0 := by
  simpa using mono_mem (P := P) (n := n) 0 0 1 (j := 0) (by simp)

instance : SetLike.GradedMonoid (Gr P n) where
  one_mem := by simpa using mono_mem (P := P) (n := n) 0 0 0 (j := 0) (by simp)
  mul_mem := by
    intro i j a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    rw [Gr, Gr, Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, b, c, h, rfl⟩, _, ⟨a', b', c', h', rfl⟩, rfl⟩
    have := mono_mem (P := P) (n := n) (a + a') (b + b') (c + c') (j := i + j)
      (by push_cast; linarith)
    have e : gx P n ^ a * gy P n ^ b * gz P n ^ c * (gx P n ^ a' * gy P n ^ b' * gz P n ^ c') =
        gx P n ^ (a + a') * gy P n ^ (b + b') * gz P n ^ (c + c') := by ring
    change gx P n ^ a * gy P n ^ b * gz P n ^ c *
      (gx P n ^ a' * gy P n ^ b' * gz P n ^ c') ∈ Gr P n (i + j)
    rw [e]; exact this

theorem of_eq {i j : ℤ} (h : i = j) {a : Gr P n i} {b : Gr P n j} (hab : (a : Coord P n) = b) :
    DirectSum.of (fun i => Gr P n i) i a = DirectSum.of (fun i => Gr P n i) j b := by
  subst h; rw [Subtype.ext hab]

theorem gx_pow_mul_gy_mem : gx P n ^ n * gy P n ∈ Gr P n 0 := by
  simpa using mono_mem (P := P) (n := n) n 1 0 (j := 0) (by simp)

theorem aeval_of_gz (p : ℂ[X]) : ∃ h : aeval (gz P n) p ∈ Gr P n 0,
    aeval (DirectSum.of (fun i => Gr P n i) 0 ⟨gz P n, gz_mem⟩) p =
      DirectSum.of (fun i => Gr P n i) 0 ⟨aeval (gz P n) p, h⟩ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨h1, hp⟩ := hp
    obtain ⟨h2, hq⟩ := hq
    refine ⟨by rw [map_add]; exact add_mem h1 h2, ?_⟩
    rw [map_add, hp, hq, ← map_add]
    exact of_eq rfl (map_add (aeval (gz P n)) p q).symm
  | monomial k c =>
    have h1 : gz P n ^ k ∈ Gr P n 0 := by
      simpa using mono_mem (P := P) (n := n) 0 0 k (j := 0) (by simp)
    have e : aeval (gz P n) (monomial k c) = c • gz P n ^ k := by
      rw [aeval_monomial]; exact (Algebra.smul_def c _).symm
    refine ⟨by rw [e]; exact Submodule.smul_mem _ _ h1, ?_⟩
    have e2 : DirectSum.of (fun i => Gr P n i) 0 ⟨gz P n, gz_mem⟩ ^ k =
        DirectSum.of (fun i => Gr P n i) 0 ⟨_, h1⟩ := by
      rw [DirectSum.ofPow]; exact of_eq (by simp) rfl
    rw [aeval_monomial, ← Algebra.smul_def, e2]
    refine ((DirectSum.lof ℂ ℤ (fun i => Gr P n i) 0).map_smul c ⟨_, h1⟩).symm.trans ?_
    exact of_eq rfl e.symm

/-- The decomposition into homogeneous parts. -/
noncomputable def dec (P : ℂ[X]) (n : ℕ) : Coord P n →ₐ[ℂ] ⨁ i, Gr P n i :=
  lift (DirectSum.of (fun i => Gr P n i) 1 ⟨_, gx_mem⟩)
    (DirectSum.of (fun i => Gr P n i) (-n) ⟨_, gy_mem⟩)
    (DirectSum.of (fun i => Gr P n i) 0 ⟨_, gz_mem⟩) (by
      obtain ⟨h, e⟩ := aeval_of_gz (P := P) (n := n) P
      rw [e, DirectSum.ofPow, DirectSum.of_mul_of]
      exact of_eq (by simp) (rel P n))

theorem dec_of_mem {i : ℤ} (a : Coord P n) (h : a ∈ Gr P n i) :
    dec P n a = DirectSum.of (fun i => Gr P n i) i ⟨a, h⟩ := by
  induction h using Submodule.span_induction with
  | mem a h =>
    obtain ⟨a, b, c, h, rfl⟩ := h
    simp only [dec, map_mul, map_pow, lift_gx, lift_gy, lift_gz]
    rw [DirectSum.ofPow, DirectSum.ofPow, DirectSum.ofPow, DirectSum.of_mul_of,
      DirectSum.of_mul_of]
    exact of_eq (by simp [← h]; ring) rfl
  | zero => rw [map_zero]; exact (map_zero (DirectSum.of (fun i => Gr P n i) i)).symm
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | smul r a ha ih =>
    rw [map_smul, ih]
    exact ((DirectSum.lof ℂ ℤ (fun i => Gr P n i) i).map_smul r ⟨a, ha⟩).symm

noncomputable instance : GradedAlgebra (Gr P n) :=
  GradedAlgebra.ofAlgHom (Gr P n) (dec P n)
    (by apply hom_ext <;> simp [dec])
    (fun _ a => dec_of_mem a.1 a.2)

/-- The projection to degree `i`. -/
noncomputable abbrev pr (i : ℤ) : Coord P n →ₗ[ℂ] Coord P n := GradedAlgebra.proj (Gr P n) i

theorem pr_mem (i : ℤ) (a : Coord P n) : pr i a ∈ Gr P n i := (decompose (Gr P n) a i).2
theorem pr_same {i : ℤ} {a : Coord P n} (h : a ∈ Gr P n i) : pr i a = a :=
  decompose_of_mem_same _ h
theorem pr_ne {i j : ℤ} {a : Coord P n} (h : a ∈ Gr P n i) (hij : i ≠ j) : pr j a = 0 :=
  decompose_of_mem_ne _ h hij
theorem pr_mul {i l : ℤ} {a : Coord P n} (h : a ∈ Gr P n i) (b : Coord P n) :
    pr l (a * b) = a * pr (l - i) b := by
  have := DirectSum.coe_decompose_mul_add_of_left_mem (Gr P n) (i := i) (j := l - i) (b := b) h
  rwa [add_sub_cancel] at this

/-- Induction on homogeneous elements. -/
theorem hom_induction {p : Coord P n → Prop} (h0 : p 0) (hh : ∀ i, ∀ a ∈ Gr P n i, p a)
    (ha : ∀ a b, p a → p b → p (a + b)) (a : Coord P n) : p a :=
  Decomposition.inductionOn (Gr P n) h0 (fun {i} m => hh i m m.2) ha a

/-- The elements whose homogeneous parts have degree at least `j`. -/
noncomputable def W (P : ℂ[X]) (n : ℕ) (j : ℤ) : Submodule ℂ (Coord P n) where
  carrier := {a | ∀ l < j, pr l a = 0}
  zero_mem' := fun l _ => map_zero _
  add_mem' := fun ha hb l hl => by rw [map_add, ha l hl, hb l hl, add_zero]
  smul_mem' := fun r a ha l hl => by rw [map_smul, ha l hl, smul_zero]

theorem W_anti {i j : ℤ} (h : i ≤ j) : W P n j ≤ W P n i := fun _ ha l hl => ha l (by omega)

theorem Gr_le_W {i j : ℤ} (h : j ≤ i) : Gr P n i ≤ W P n j := fun _ ha l hl => pr_ne ha (by omega)

theorem mul_mem_W {i j : ℤ} {a b : Coord P n} (ha : a ∈ Gr P n i) (hb : b ∈ W P n j) :
    a * b ∈ W P n (i + j) := fun l hl => by rw [pr_mul ha, hb _ (by omega), mul_zero]

theorem exists_W (a : Coord P n) : ∃ j, a ∈ W P n j := by
  induction a using hom_induction with
  | h0 => exact ⟨0, zero_mem _⟩
  | hh i a ha => exact ⟨i, Gr_le_W le_rfl ha⟩
  | ha a b ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact ⟨min i j, add_mem (W_anti (min_le_left _ _) hi) (W_anti (min_le_right _ _) hj)⟩

/-- A subspace that contains all homogeneous parts of `a` contains `a`. -/
theorem mem_of_pr_mem {a : Coord P n} (S : Submodule ℂ (Coord P n)) (h : ∀ i, pr i a ∈ S) :
    a ∈ S := by
  classical
  rw [← DirectSum.sum_support_decompose (Gr P n) a]
  exact Submodule.sum_mem _ fun i _ => h i

/-! ### Divisibility of homogeneous elements -/

theorem dvd_of_gen {j : ℤ} {d : Coord P n}
    (h : ∀ a b c : ℕ, (a : ℤ) - n * b = j → d ∣ gx P n ^ a * gy P n ^ b * gz P n ^ c)
    {a : Coord P n} (ha : a ∈ Gr P n j) : d ∣ a := by
  induction ha using Submodule.span_induction with
  | mem a h' => obtain ⟨a, b, c, h', rfl⟩ := h'; exact h a b c h'
  | zero => exact dvd_zero _
  | add a b _ _ ha hb => exact dvd_add ha hb
  | smul r a _ ha =>
    have e : r • a = algebraMap ℂ (Coord P n) r * a := Algebra.smul_def r a
    rw [e]; exact Dvd.dvd.mul_left ha _

theorem gy_dvd (hn : 1 ≤ n) {j : ℤ} (hj : j ≤ -n) {a : Coord P n} (ha : a ∈ Gr P n j) :
    gy P n ∣ a := by
  refine dvd_of_gen (fun a b c h => ?_) ha
  have hb : b ≠ 0 := by rintro rfl; simp at h; omega
  exact ((dvd_pow_self _ hb).mul_left _).mul_right _

theorem gx_dvd {j : ℤ} (hj : 0 < j ∨ ¬ (n : ℤ) ∣ j) {a : Coord P n} (ha : a ∈ Gr P n j) :
    gx P n ∣ a := by
  refine dvd_of_gen (fun a b c h => ?_) ha
  have hb : a ≠ 0 := by
    rintro rfl
    rcases hj with hj | hj
    · have : (0 : ℤ) ≤ n * b := by positivity
      simp at h; omega
    · exact hj ⟨-b, by rw [← h]; push_cast; ring⟩
  exact ((dvd_pow_self _ hb).mul_right _).mul_right _

theorem gx_pow_dvd {j : ℤ} (hj : (n : ℤ) ∣ j + 1) {a : Coord P n} (ha : a ∈ Gr P n j) :
    gx P n ^ (n - 1) ∣ a := by
  refine dvd_of_gen (fun a b c h => ?_) ha
  have hb : n - 1 ≤ a := by
    have h1 : (n : ℤ) ∣ (a + 1 : ℕ) := by
      have : ((a + 1 : ℕ) : ℤ) = (j + 1) + n * b := by push_cast; linarith
      rw [this]; exact dvd_add hj (dvd_mul_right _ _)
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h1)
    omega
  exact ((pow_dvd_pow _ hb).mul_right _).mul_right _

/-! ### Homogeneous parts of a derivation -/

variable (E : Derivation ℂ (Coord P n) (Coord P n)) (d : ℤ)

/-- The part of degree `d` of `E`, as a linear map. -/
noncomputable def compLin : Coord P n →ₗ[ℂ] Coord P n :=
  (DirectSum.toModule ℂ ℤ (Coord P n)
    (fun i => (pr (i + d)) ∘ₗ (E : Coord P n →ₗ[ℂ] Coord P n) ∘ₗ (Gr P n i).subtype)) ∘ₗ
    (DirectSum.decomposeLinearEquiv (Gr P n)).toLinearMap

theorem compLin_hom {i : ℤ} {a : Coord P n} (h : a ∈ Gr P n i) :
    compLin E d a = pr (i + d) (E a) := by
  simp only [compLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
  rw [decompose_of_mem _ h]
  exact DirectSum.toModule_lof ℂ i _

theorem compLin_mul (a b : Coord P n) :
    compLin E d (a * b) = a • compLin E d b + b • compLin E d a := by
  induction a using hom_induction with
  | h0 => simp
  | ha a a' h h' => rw [add_mul, map_add, h, h', map_add]; simp only [smul_eq_mul]; ring
  | hh i a ha =>
    induction b using hom_induction with
    | h0 => simp
    | ha b b' h h' => rw [mul_add, map_add, h, h', map_add]; simp only [smul_eq_mul]; ring
    | hh j b hb =>
      rw [compLin_hom E d (SetLike.mul_mem_graded ha hb), compLin_hom E d ha, compLin_hom E d hb,
        Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, pr_mul ha, pr_mul hb,
        smul_eq_mul, smul_eq_mul]
      congr 3 <;> congr 1 <;> ring

/-- The part of degree `d` of `E`. -/
noncomputable def comp : Derivation ℂ (Coord P n) (Coord P n) :=
  Derivation.mk' (compLin E d) (compLin_mul E d)

theorem comp_hom {i : ℤ} {a : Coord P n} (h : a ∈ Gr P n i) : comp E d a = pr (i + d) (E a) :=
  compLin_hom E d h

theorem comp_mem {i : ℤ} {a : Coord P n} (h : a ∈ Gr P n i) : comp E d a ∈ Gr P n (i + d) := by
  rw [comp_hom E d h]; exact pr_mem _ _

/-- `E` raises degrees by at least `d`. -/
def Raises : Prop := ∀ i, ∀ a ∈ Gr P n i, E a ∈ W P n (i + d)

variable {E d}

theorem Raises.W (h : Raises E d) {j : ℤ} {b : Coord P n}
    (hb : b ∈ DanielewskiSurfaces.W P n j) : E b ∈ DanielewskiSurfaces.W P n (j + d) := by
  refine mem_of_pr_mem ((DanielewskiSurfaces.W P n (j + d)).comap
    (E : Coord P n →ₗ[ℂ] Coord P n)) fun i => ?_
  change E (DanielewskiSurfaces.pr i b) ∈ DanielewskiSurfaces.W P n (j + d)
  by_cases hi : i < j
  · rw [hb i hi, map_zero]; exact zero_mem _
  · exact W_anti (by omega) (h i _ (pr_mem i b))

theorem Raises.pr (h : Raises E d) {j : ℤ} {b : Coord P n} (hb : b ∈ DanielewskiSurfaces.W P n j) :
    pr (j + d) (E b) = comp E d (pr j b) := by
  have h1 : b - DanielewskiSurfaces.pr j b ∈ DanielewskiSurfaces.W P n (j + 1) := by
    intro l hl
    rw [map_sub]
    by_cases hlj : l = j
    · subst hlj; rw [pr_same (pr_mem _ _), sub_self]
    · rw [hb l (by omega), pr_ne (pr_mem _ _) (Ne.symm hlj), sub_zero]
  have h2 := h.W h1 (j + d) (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at h2
  rw [h2, comp_hom E d (pr_mem _ _)]

/-- The lowest part of a locally nilpotent derivation is locally nilpotent. -/
theorem Raises.locallyNilpotent (h : Raises E d) (hE : LocallyNilpotent E) :
    LocallyNilpotent (comp E d) := by
  have key : ∀ (i : ℤ) (a : Coord P n), a ∈ Gr P n i → ∀ k : ℕ,
      E^[k] a ∈ DanielewskiSurfaces.W P n (i + k * d) ∧
        DanielewskiSurfaces.pr (i + k * d) (E^[k] a) = (comp E d)^[k] a := by
    intro i a ha k
    induction k with
    | zero => simpa using ⟨Gr_le_W le_rfl ha, pr_same ha⟩
    | succ k ih =>
      have e : i + ((k + 1 : ℕ) : ℤ) * d = i + k * d + d := by push_cast; ring
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, ← ih.2]
      exact ⟨h.W ih.1, h.pr ih.1⟩
  have key2 : ∀ (i : ℤ) (a : Coord P n), a ∈ Gr P n i → ∃ k : ℕ, (comp E d)^[k] a = 0 := by
    intro i a ha
    obtain ⟨k, hk⟩ := hE a
    exact ⟨k, by rw [← (key i a ha k).2, hk, map_zero]⟩
  apply locallyNilpotent_of_adjoin _ _ (adjoin_eq_top P n)
  rintro a (rfl | rfl | rfl)
  exacts [key2 _ _ gx_mem, key2 _ _ gy_mem, key2 _ _ gz_mem]

theorem raises_succ (h : Raises E d) (h0 : comp E d = 0) : Raises E (d + 1) := by
  intro i a ha l hl
  by_cases hl' : l < i + d
  · exact h i a ha l hl'
  · obtain rfl : l = i + d := by omega
    rw [← comp_hom E d ha, h0]; rfl

variable (E) in
theorem exists_raises : ∃ d, Raises E d := by
  obtain ⟨i, hi⟩ := exists_W (E (gx P n))
  obtain ⟨j, hj⟩ := exists_W (E (gy P n))
  obtain ⟨k, hk⟩ := exists_W (E (gz P n))
  obtain ⟨d, h1, h2, h3⟩ : ∃ d : ℤ, 1 + d ≤ i ∧ -n + d ≤ j ∧ 0 + d ≤ k :=
    ⟨min (i - 1) (min (j + n) k), by omega, by omega, by omega⟩
  refine ⟨d, ?_⟩
  let Q : ℤ → Coord P n → Prop := fun i a => a ∈ Gr P n i ∧ E a ∈ W P n (i + d)
  have hmul : ∀ {i j a b}, Q i a → Q j b → Q (i + j) (a * b) := by
    rintro i j a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨SetLike.mul_mem_graded ha hb, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (W_anti (by omega) (mul_mem_W ha hb')) (W_anti (by omega) (mul_mem_W hb ha'))
  have hpow : ∀ {i a}, Q i a → ∀ k : ℕ, Q (k * i) (a ^ k) := by
    intro i a h k
    induction k with
    | zero =>
      refine ⟨by simpa using (SetLike.GradedOne.one_mem : (1 : Coord P n) ∈ Gr P n 0), ?_⟩
      rw [pow_zero, Derivation.map_one_eq_zero]; exact zero_mem _
    | succ k ih =>
      have := hmul ih h
      rw [pow_succ]
      convert this using 1
      push_cast; ring
  have hx : Q 1 (gx P n) := ⟨gx_mem, W_anti h1 hi⟩
  have hy : Q (-n) (gy P n) := ⟨gy_mem, W_anti h2 hj⟩
  have hz : Q 0 (gz P n) := ⟨gz_mem, W_anti h3 hk⟩
  intro i a ha
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨a, b, c, h, rfl⟩ := h
    have := (hmul (hmul (hpow hx a) (hpow hy b)) (hpow hz c)).2
    exact W_anti (by rw [← h]; apply le_of_eq; ring) this
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    have e : E (r • a) = r • E a := E.toLinearMap.map_smul r a
    rw [e]; exact Submodule.smul_mem _ _ ha

end DanielewskiSurfaces
