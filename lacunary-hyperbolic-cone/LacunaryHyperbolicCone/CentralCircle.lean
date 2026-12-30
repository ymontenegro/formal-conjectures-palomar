/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.Assembly

@[expose] public section

/-!
# The cone of the central kernel is a circle

`cₙ` is the image of `Rₙ` in `G`. By Lemma 5.10, `|cₙ^z|` is comparable with `dₙ·‖z/kₙ‖` in `ℝ/ℤ`.
An element of the kernel of length `O(dₙ)` equals `cₙ^z` up to an error `∑_{i<n} kᵢrᵢ = o(dₙ)`.
Each exponent of `cⱼ` is reduced modulo its own `kⱼ`.
-/
noncomputable section
namespace LacunaryHyperbolic

open ConeModels Relators Assembly Filter Topology
namespace CentralCircle

variable (R : ℕ → Word) (k : ℕ → ℕ)

/-- The image of `Rₙ` in `G`. -/
def cc (n : ℕ) : GG R k := PresentedGroup.mk (rels R k) (FreeGroup.mk (R n))

abbrev wl (g : GG R k) : ℕ := (pgen (rels R k)).wordLength g

theorem wordProd_eq (S : Set (FreeGroup (Fin 2))) (w : Word) :
    (pgen S).wordProd w = PresentedGroup.mk S (FreeGroup.mk w) := by
  have h : (pgen S).lift = PresentedGroup.mk S := by ext i; simp [pgen, PresentedGroup.of]
  exact congrArg (fun f : FreeGroup (Fin 2) →* PresentedGroup S ↦ f (FreeGroup.mk w)) h

theorem cc_central (n : ℕ) : cc R k n ∈ Subgroup.center (GG R k) := rel_central R k n

theorem cc_pow_k (n : ℕ) : cc R k n ^ k n = 1 := by
  rw [cc, ← map_pow]; exact PresentedGroup.one_of_mem (Or.inl ⟨n, rfl⟩)

theorem cc_ker (n : ℕ) : cc R k n ∈ (proj R k).ker := by
  rw [ker_eq]; exact Subgroup.subset_closure ⟨n, rfl⟩

theorem pow_word (n e : ℕ) : cc R k n ^ e = eval R k (List.replicate e (R n)).flatten := by
  rw [cc, ← map_pow, eval, FreeGroup.pow_mk]

theorem wl_pow_le (n e : ℕ) : wl R k (cc R k n ^ e) ≤ e * (R n).length := by
  rw [pow_word, eval, ← wordProd_eq]
  refine ((pgen (rels R k)).wordLength_wordProd_le _).trans ?_
  simp

variable {R k} (hA : LengthComparison) (hR : ClassicalData R) (hE : Scales R k)

include hA hR hE in
theorem le_wl_pow (n e : ℕ) (he : 2 * e ≤ k n) :
    e * (R n).length ≤ 8 * wl R k (cc R k n ^ e) := by
  obtain ⟨V, hV, hVe⟩ := (pgen (rels R k)).exists_isGeodesic (cc R k n ^ e)
  have h := hA R k hR hE.two_le n (List.replicate e (R n)).flatten
    ⟨[], (List.replicate (k n - e) (R n)).flatten, by
      rw [List.nil_append, ← List.flatten_append, List.replicate_append_replicate]
      congr 2; omega⟩
    (by simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he) V
    (by rw [← pow_word, ← hVe, wordProd_eq]; rfl)
  rw [wl, ← hVe, hV.eq]
  simpa using h

/-- The point `z/k` of the circle. -/
def ang (k : ℕ) (z : ℤ) : AddCircle (1 : ℝ) := ((z / k : ℝ) : AddCircle (1 : ℝ))

theorem ang_sub (k : ℕ) (y z : ℤ) : ang k (y - z) = ang k y - ang k z := by
  rw [ang, ang, ang, ← AddCircle.coe_sub]; congr 1; push_cast; ring

/-- Balanced representative of a power. -/
theorem balanced (hk : ∀ n, 2 ≤ k n) (n : ℕ) (z : ℤ) : ∃ e : ℕ, 2 * e ≤ k n ∧
    wl R k (cc R k n ^ z) = wl R k (cc R k n ^ e) ∧ (e : ℝ) = k n * ‖ang (k n) z‖ ∧
    (e = 0 → cc R k n ^ z = 1) := by
  have hk0 : (0 : ℝ) < k n := by exact_mod_cast (by have := hk n; omega : 0 < k n)
  set q : ℤ := round ((z : ℝ) / k n)
  set y : ℤ := z - q * k n with hy
  have hzy : cc R k n ^ z = cc R k n ^ y := by
    have h1 : z = y + k n * q := by rw [hy]; ring
    rw [h1, zpow_add, zpow_mul, zpow_natCast, cc_pow_k, one_zpow, mul_one]
  have hnorm : ((y.natAbs : ℕ) : ℝ) = k n * ‖ang (k n) z‖ := by
    rw [ang, show ‖(((z : ℝ) / k n : ℝ) : AddCircle (1 : ℝ))‖ = |(z : ℝ) / k n - q| from
      UnitAddCircle.norm_eq, ← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0, Nat.cast_natAbs, Int.cast_abs]
    congr 1; rw [hy]; push_cast; field_simp
  refine ⟨y.natAbs, ?_, ?_, hnorm, fun h ↦ ?_⟩
  · have h1 : ‖ang (k n) z‖ ≤ 1 / 2 := by
      have := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := ang (k n) z)
      simpa using this
    have h2 : (2 * y.natAbs : ℝ) ≤ k n := by rw [hnorm]; nlinarith
    exact_mod_cast h2
  · rw [hzy]
    rcases Int.natAbs_eq y with h | h
    · conv_lhs => rw [h, zpow_natCast]
    · conv_lhs => rw [h, zpow_neg, zpow_natCast]
      exact (pgen (rels R k)).wordLength_inv _
  · rw [hzy, Int.natAbs_eq_zero.mp h, zpow_zero]

include hE in
theorem wl_le (n : ℕ) (z : ℤ) : (wl R k (cc R k n ^ z) : ℝ) ≤ esc R k n * ‖ang (k n) z‖ := by
  obtain ⟨e, -, h1, h2, -⟩ := balanced (R := R) hE.two_le n z
  have h3 : (wl R k (cc R k n ^ e) : ℝ) ≤ e * rl R n := by
    unfold rl; exact_mod_cast wl_pow_le R k n e
  rw [h1]; refine h3.trans (le_of_eq ?_); rw [h2, esc]; ring

include hA hR hE in
theorem le_wl (n : ℕ) (z : ℤ) : esc R k n * ‖ang (k n) z‖ ≤ 8 * wl R k (cc R k n ^ z) := by
  obtain ⟨e, h0, h1, h2, -⟩ := balanced (R := R) hE.two_le n z
  have h3 : (e * rl R n : ℝ) ≤ 8 * (wl R k (cc R k n ^ e) : ℝ) := by
    unfold rl; exact_mod_cast le_wl_pow hA hR hE n e h0
  rw [h1]; refine le_trans (le_of_eq ?_) h3; rw [h2, esc]; ring

include hA hR hE in
theorem one_or (n : ℕ) (z : ℤ) : cc R k n ^ z = 1 ∨ rl R n ≤ 8 * wl R k (cc R k n ^ z) := by
  obtain ⟨e, h0, h1, -, h3⟩ := balanced (R := R) hE.two_le n z
  rcases Nat.eq_zero_or_pos e with h | h
  · exact .inl (h3 h)
  · right
    have h4 : (e * rl R n : ℝ) ≤ 8 * (wl R k (cc R k n ^ e) : ℝ) := by
      unfold rl; exact_mod_cast le_wl_pow hA hR hE n e h0
    rw [h1]
    exact (le_mul_of_one_le_left (rl_pos hR n).le (by exact_mod_cast h)).trans h4

/-! ## Filtration of the kernel -/

variable (R k) in
def Fil : ℕ → Subgroup (GG R k)
  | 0 => ⊥
  | m + 1 => Fil m ⊔ Subgroup.zpowers (cc R k m)

def sg (R : ℕ → Word) (k : ℕ → ℕ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, esc R k i

theorem fil_succ (m : ℕ) (g : GG R k) :
    g ∈ Fil R k (m + 1) ↔ ∃ h ∈ Fil R k m, ∃ z : ℤ, g = h * cc R k m ^ z := by
  have hc : Subgroup.zpowers (cc R k m) ≤ Subgroup.center (GG R k) := by
    rw [Subgroup.zpowers_le]; exact cc_central R k m
  have : (Subgroup.zpowers (cc R k m)).Normal := ⟨fun x hx g ↦ by
    rw [Subgroup.mem_center_iff.mp (hc hx) g, mul_inv_cancel_right]; exact hx⟩
  rw [Fil, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨h, hh, _, ⟨z, rfl⟩, rfl⟩; exact ⟨h, hh, z, rfl⟩
  · rintro ⟨h, hh, z, rfl⟩; exact ⟨h, hh, _, ⟨z, rfl⟩, rfl⟩

theorem fil_mono : Monotone (Fil R k) := monotone_nat_of_le_succ fun _ ↦ le_sup_left

theorem exists_fil {g : GG R k} (hg : g ∈ (proj R k).ker) : ∃ m, g ∈ Fil R k m := by
  rw [ker_eq] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨n + 1, (fil_succ n _).mpr ⟨1, one_mem _, 1, by simp [cc]⟩⟩
  | one => exact ⟨0, one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, mul_mem (fil_mono (le_max_left _ _) ha) (fil_mono (le_max_right _ _) hb)⟩
  | inv x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨a, inv_mem ha⟩

theorem norm_le_one (x : AddCircle (1 : ℝ)) : ‖x‖ ≤ 1 := by
  have := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)
  simp at this; linarith

theorem wl_mul (g h : GG R k) : (wl R k (g * h) : ℝ) ≤ wl R k g + wl R k h := by
  exact_mod_cast (pgen (rels R k)).wordLength_mul_le g h

include hR hE in
theorem fil_le (m : ℕ) : ∀ g ∈ Fil R k m, (wl R k g : ℝ) ≤ sg R k m := by
  induction m with
  | zero =>
    intro g hg
    rw [Fil, Subgroup.mem_bot] at hg
    simp [hg, sg, wl]
  | succ m ih =>
    intro g hg
    obtain ⟨h, hh, z, rfl⟩ := (fil_succ m g).mp hg
    have h1 := wl_le hE m z
    have h2 := mul_le_of_le_one_right (esc_pos hR hE m).le (norm_le_one (ang (k m) z))
    have h3 := ih h hh
    have h4 := wl_mul h (cc R k m ^ z)
    rw [sg, Finset.sum_range_succ]; rw [sg] at h3; linarith

include hA hR hE in
/-- Short elements of the kernel do not involve relators after the `n`-th one. -/
theorem descend (n : ℕ) (B : ℝ) (hB : 16 * B < rl R (n + 1))
    (hs : ∀ m, n < m → 16 * sg R k m ≤ rl R m) (m : ℕ) :
    ∀ g ∈ Fil R k m, (wl R k g : ℝ) ≤ B → g ∈ Fil R k (n + 1) := by
  induction m with
  | zero => intro g hg _; exact fil_mono (Nat.zero_le _) hg
  | succ m ih =>
    intro g hg hgB
    rcases Nat.lt_or_ge n m with hm | hm
    · obtain ⟨h, hh, z, rfl⟩ := (fil_succ m g).mp hg
      rcases one_or hA hR hE m z with h1 | h1
      · rw [h1, mul_one] at hgB ⊢; exact ih h hh hgB
      · exfalso
        have h2 := fil_le hR hE m _ hh
        have h3 := wl_mul h⁻¹ (h * cc R k m ^ z)
        rw [inv_mul_cancel_left, wl, wl, (pgen (rels R k)).wordLength_inv] at h3
        have h4 := hs m hm
        have h5 : rl R (n + 1) ≤ rl R m := Nat.cast_le.mpr (hE.mono.monotone hm)
        simp only [wl] at *
        linarith
    · exact fil_mono (by omega) hg

include hA hR hE in
theorem short (C : ℝ) : ∀ᶠ n in atTop, ∀ g ∈ (proj R k).ker, (wl R k g : ℝ) ≤ C * esc R k n →
    ∃ z : ℤ, (wl R k (g⁻¹ * cc R k n ^ z) : ℝ) ≤ sg R k n := by
  have h1 : ∀ᶠ n in atTop, 16 * (C * esc R k n) < rl R (n + 1) := by
    have h2 : Tendsto (fun n ↦ 16 * C * (esc R k n / rl R (n + 1))) atTop (𝓝 0) := by
      simpa using (esc_small hR hE).const_mul (16 * C)
    filter_upwards [h2.eventually_lt_const one_pos] with n hn
    rw [← mul_div_assoc, div_lt_one (rl_pos hR _)] at hn; linarith
  have h3 : ∀ᶠ m in atTop, 16 * sg R k m ≤ rl R m := by
    filter_upwards [hE.small.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)] with m hm
    rw [div_lt_iff₀ (rl_pos hR _)] at hm; rw [sg]; linarith
  filter_upwards [h1, eventually_forall_ge_atTop.mpr h3] with n h1 h3 g hg hgB
  obtain ⟨m, hm⟩ := exists_fil hg
  obtain ⟨h, hh, z, rfl⟩ := (fil_succ n g).mp
    (descend hA hR hE n _ h1 (fun m hm ↦ h3 m hm.le) m g hm hgB)
  refine ⟨z, ?_⟩
  have e : (h * cc R k n ^ z)⁻¹ * cc R k n ^ z = h⁻¹ := by
    have hz : cc R k n ^ z ∈ Subgroup.center (GG R k) := zpow_mem (cc_central R k n) z
    rw [mul_inv_rev, mul_assoc, Subgroup.mem_center_iff.mp hz h⁻¹, inv_mul_cancel_left]
  rw [e, wl, (pgen (rels R k)).wordLength_inv]
  exact fil_le hR hE n h hh

/-! ## The circle -/

theorem dist_sub (x y : (proj R k).ker) :
    @dist _ (wmSub (pgen (rels R k)) (proj R k).ker).toDist x y =
      wl R k ((x : GG R k)⁻¹ * y) := rfl

/-- Integer approximation of a point of the circle. -/
def ap (k : ℕ → ℕ) (t : AddCircle (1 : ℝ)) (n : ℕ) : ℤ := ⌊(Quotient.out t : ℝ) * k n⌋

include hE in
theorem ap_lim (t : AddCircle (1 : ℝ)) : Tendsto (fun n ↦ ang (k n) (ap k t n)) atTop (𝓝 t) := by
  set s : ℝ := Quotient.out t
  have hs : ((s : ℝ) : AddCircle (1 : ℝ)) = t := Quotient.out_eq t
  have hk : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hE.k_top
  have hpos : ∀ n, (0 : ℝ) < k n := fun n ↦ by
    exact_mod_cast (by have := hE.two_le n; omega : 0 < k n)
  have h1 : Tendsto (fun n ↦ ((⌊s * k n⌋ : ℤ) : ℝ) / (k n : ℝ)) atTop (𝓝 s) := by
    have h0 : Tendsto (fun n ↦ s - ((k n : ℝ))⁻¹) atTop (𝓝 s) := by
      simpa using hk.inv_tendsto_atTop.const_sub s
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ ?_)
    · have := Int.lt_floor_add_one (s * k n)
      show s - ((k n : ℝ))⁻¹ ≤ _
      rw [le_div_iff₀ (hpos n), sub_mul, inv_mul_cancel₀ (hpos n).ne']; linarith
    · show _ ≤ s
      rw [div_le_iff₀ (hpos n)]; exact Int.floor_le _
  have h2 := ((AddCircle.continuous_mk' (1 : ℝ)).tendsto s).comp h1
  have h3 : Tendsto (fun n ↦ ang (k n) (ap k t n)) atTop (𝓝 ((s : ℝ) : AddCircle (1 : ℝ))) := h2
  rwa [hs] at h3

/-- The element `cₙ^z` of the kernel. -/
def kz (R : ℕ → Word) (k : ℕ → ℕ) (n : ℕ) (z : ℤ) : (proj R k).ker :=
  ⟨cc R k n ^ z, zpow_mem (cc_ker R k n) z⟩

abbrev kd : Dist (proj R k).ker := (wmSub (pgen (rels R k)) (proj R k).ker).toDist

theorem dist_kz (n : ℕ) (y z : ℤ) :
    @dist _ kd (kz R k n y) (kz R k n z) = wl R k (cc R k n ^ (z - y)) := by
  rw [dist_sub]; simp only [kz]
  rw [← zpow_neg, ← zpow_add, neg_add_eq_sub]

theorem dist_kone (x : (proj R k).ker) :
    @dist _ kd x 1 = wl R k (x : GG R k) := by
  rw [dist_sub, Subgroup.coe_one, mul_one, wl, (pgen (rels R k)).wordLength_inv]

variable {ω : Ultrafilter ℕ}

include hR hE in
/-- The sequence `cₙ^{zₙ}` is bounded at scale `dₙ`. -/
theorem kz_bdd (z : ℕ → ℤ) (n : ℕ) : @dist _ kd (kz R k n (z n)) 1 / esc R k n ≤ 1 := by
  rw [dist_kone, div_le_one (esc_pos hR hE n)]
  exact (wl_le hE n _).trans (mul_le_of_le_one_right (esc_pos hR hE n).le (norm_le_one _))

/-- The same sequence, as a bounded point. -/
def sz (hR : ClassicalData R) (hE : Scales R k) (ω : Ultrafilter ℕ) (z : ℕ → ℤ) :
    @BoundedSeq (proj R k).ker _ (wmSub (pgen (rels R k)) (proj R k).ker) (esc R k) ω :=
  ⟨fun n ↦ kz R k n (z n), 1, Eventually.of_forall (kz_bdd hR hE z)⟩

include hA hR hE in
/-- The argument for any space that realizes the limit. -/
theorem exists_circle_of_limit (hω : (ω : Filter ℕ) ≤ cofinite) {X : Type} [MetricSpace X]
    (pj : @BoundedSeq (proj R k).ker _ (wmSub (pgen (rels R k)) (proj R k).ker) (esc R k) ω → X)
    (hpj : Function.Surjective pj)
    (hlim : ∀ a b, Tendsto (fun n ↦ @dist _ kd (a.1 n) (b.1 n) / esc R k n) (ω : Filter ℕ)
      (𝓝 (dist (pj a) (pj b)))) :
    ∃ f : X ≃ AddCircle (1 : ℝ), ∃ L : ℝ, 0 < L ∧ ∀ x y : X,
      dist (f x) (f y) ≤ L * dist x y ∧ dist x y ≤ L * dist (f x) (f y) := by
  classical
  have hω' : (ω : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hω
  have hd := esc_pos hR hE
  let Φ : AddCircle (1 : ℝ) → X := fun t ↦ pj (sz hR hE ω (ap k t))
  have hap : ∀ t, Tendsto (fun n ↦ ang (k n) (ap k t n)) (ω : Filter ℕ) (𝓝 t) :=
    fun t ↦ (ap_lim hE t).mono_left hω'
  have hdist : ∀ s t, dist (Φ s) (Φ t) ≤ dist s t ∧ dist s t ≤ 8 * dist (Φ s) (Φ t) := by
    intro s t
    have h1 := hlim (sz hR hE ω (ap k s)) (sz hR hE ω (ap k t))
    have h2 : Tendsto (fun n ↦ ‖ang (k n) (ap k t n - ap k s n)‖) (ω : Filter ℕ)
        (𝓝 (dist s t)) := by
      rw [dist_comm, dist_eq_norm]
      simp only [ang_sub]
      exact ((hap t).sub (hap s)).norm
    constructor
    · refine le_of_tendsto_of_tendsto' h1 h2 fun n ↦ ?_
      have h3 := wl_le hE n (ap k t n - ap k s n)
      rw [← dist_kz] at h3
      exact (div_le_iff₀ (hd n)).mpr (by rw [mul_comm]; exact h3)
    · refine le_of_tendsto_of_tendsto' h2 (h1.const_mul 8) fun n ↦ ?_
      have h3 := le_wl hA hR hE n (ap k t n - ap k s n)
      rw [← dist_kz] at h3
      rw [← mul_div_assoc, le_div_iff₀ (hd n), mul_comm]; exact h3
  have hinj : Function.Injective Φ := by
    intro s t h
    have h1 := (hdist s t).2
    rw [h, dist_self, mul_zero] at h1
    exact dist_le_zero.mp h1
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨u, rfl⟩ := hpj y
    obtain ⟨C, hC⟩ := u.2
    let P : ℕ → ℤ → Prop := fun n z ↦
      (wl R k (((u.1 n : (proj R k).ker) : GG R k)⁻¹ * cc R k n ^ z) : ℝ) ≤ sg R k n
    have hz : ∀ᶠ n in (ω : Filter ℕ), ∃ z, P n z := by
      filter_upwards [hC, (short hA hR hE C).filter_mono hω'] with n h1 h2
      refine h2 _ (u.1 n).2 ?_
      have h3 := (div_le_iff₀ (hd n)).mp h1
      exact (dist_kone (u.1 n)).symm.trans_le h3
    let z : ℕ → ℤ := fun n ↦ if h : ∃ z, P n z then h.choose else 0
    have hzP : ∀ᶠ n in (ω : Filter ℕ), P n (z n) := hz.mono fun n h ↦ by
      simp only [z, h, dite_true]; exact h.choose_spec
    obtain ⟨t, -, ht⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).ultrafilter_le_nhds
      (ω.map fun n ↦ ang (k n) (z n)) (by simp)
    have ht : Tendsto (fun n ↦ ang (k n) (z n)) (ω : Filter ℕ) (𝓝 t) := ht
    refine ⟨t, ?_⟩
    have h1 := hlim u (sz hR hE ω (ap k t))
    have h2 : Tendsto (fun n ↦ sg R k n / rl R n + ‖ang (k n) (ap k t n) - ang (k n) (z n)‖)
        (ω : Filter ℕ) (𝓝 0) := by
      have h0 := (hE.small.mono_left hω').add ((hap t).sub ht).norm
      rw [sub_self, norm_zero, add_zero] at h0
      exact h0
    have h3 : ∀ᶠ n in (ω : Filter ℕ),
        @dist _ kd (u.1 n) (kz R k n (ap k t n)) / esc R k n ≤
          sg R k n / rl R n + ‖ang (k n) (ap k t n) - ang (k n) (z n)‖ := by
      filter_upwards [hzP] with n hn
      have h4 := wl_le hE n (ap k t n - z n)
      have h5 := wl_mul (((u.1 n : (proj R k).ker) : GG R k)⁻¹ * cc R k n ^ z n)
        (cc R k n ^ (ap k t n - z n))
      rw [mul_assoc, ← zpow_add, add_sub_cancel] at h5
      have h6 : 0 ≤ sg R k n := Finset.sum_nonneg fun i _ ↦ (hd i).le
      have h7 : sg R k n / esc R k n ≤ sg R k n / rl R n := by
        refine div_le_div_of_nonneg_left h6 (rl_pos hR n) ?_
        exact le_mul_of_one_le_left (rl_pos hR n).le
          (by exact_mod_cast (by have := hE.two_le n; omega : 1 ≤ k n))
      have h8 : @dist _ kd (u.1 n) (kz R k n (ap k t n)) ≤
          sg R k n + esc R k n * ‖ang (k n) (ap k t n - z n)‖ := by
        rw [dist_sub]; exact h5.trans (add_le_add hn h4)
      calc _ ≤ (sg R k n + esc R k n * ‖ang (k n) (ap k t n - z n)‖) / esc R k n :=
            div_le_div_of_nonneg_right h8 (hd n).le
        _ = sg R k n / esc R k n + ‖ang (k n) (ap k t n) - ang (k n) (z n)‖ := by
            rw [add_div, mul_div_cancel_left₀ _ (hd n).ne', ang_sub]
        _ ≤ _ := by gcongr
    have h4 : dist (α := X) (pj u) (Φ t) ≤ 0 := le_of_tendsto_of_tendsto h1 h2 h3
    exact (dist_le_zero.mp h4).symm
  let e := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  refine ⟨e.symm, 8, by norm_num, fun x y ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hdist (e.symm x) (e.symm y)
  have hx : Φ (e.symm x) = x := e.apply_symm_apply x
  have hy : Φ (e.symm y) = y := e.apply_symm_apply y
  rw [hx, hy] at h1 h2
  exact ⟨h2, h1.trans (by linarith [dist_nonneg (x := e.symm x) (y := e.symm y)])⟩

include hA hR hE in
theorem exists_circle (hω : (ω : Filter ℕ) ≤ cofinite)
    (M : SCone (pgen (rels R k)) (proj R k).ker (esc R k) ω) :
    ∃ f : Pts M ≃ AddCircle (1 : ℝ), ∃ L : ℝ, 0 < L ∧ ∀ x y : Pts M,
      dist (f x) (f y) ≤ L * dist x y ∧ dist x y ≤ L * dist (f x) (f y) := by
  let : MetricSpace (proj R k).ker := wmSub (pgen (rels R k)) (proj R k).ker
  exact exists_circle_of_limit hA hR hE hω M.project M.surjective M.distance_limit

theorem kernelCircle (hA : LengthComparison) : KernelCircle :=
  fun _ _ hR hE _ hω M ↦ exists_circle hA hR hE hω M

end CentralCircle

end LacunaryHyperbolic
