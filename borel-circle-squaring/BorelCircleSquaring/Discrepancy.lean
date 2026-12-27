/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Discrepancy and the real flow

Two steps of the proof of Marks and Unger, for `ℤᵈ` acting on the torus by random translations:
the discrepancy estimate (Lemma 2.1), obtained here from a second moment, and the bounded Borel
real flow (Lemma 4.2).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[expose] public noncomputable section

/-! ## The variance of the number of visits to `K`, averaged over the point and over `u` -/

open MeasureTheory Set
namespace MarksUnger

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [DivisibleBy G ℤ] {d : ℕ}

/-- The shift `n·u = ∑ nᵢ uᵢ`. -/
def shift (n : Fin d → ℤ) : (Fin d → G) →+ G where
  toFun u := ∑ i, n i • u i
  map_zero' := by simp
  map_add' u w := by simp [Finset.sum_add_distrib]

lemma continuous_shift (n : Fin d → ℤ) : Continuous (shift (G := G) n) := by
  change Continuous fun u : Fin d → G => ∑ i, n i • u i
  fun_prop

lemma surjective_shift {n : Fin d → ℤ} (hn : n ≠ 0) : Function.Surjective (shift (G := G) n) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  intro a
  refine ⟨Pi.single i (DivisibleBy.div a (n i)), ?_⟩
  change ∑ j, n j • (Pi.single i (DivisibleBy.div a (n i)) : Fin d → G) j = a
  rw [Finset.sum_eq_single i]
  · simpa using DivisibleBy.div_cancel a hi
  · intro j _ hj; simp [hj]
  · simp

variable (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

/-- The product measure on pairs `(y, u)`. -/
abbrev prodMeasure (d : ℕ) : Measure (G × (Fin d → G)) := μ.prod (Measure.pi fun _ => μ)

/-- The map `(y, u) ↦ y - n·u`. -/
def position (n : Fin d → ℤ) : (G × (Fin d → G)) →+ G :=
  AddMonoidHom.fst _ _ - (shift n).comp (AddMonoidHom.snd _ _)

lemma continuous_position (n : Fin d → ℤ) : Continuous (position (G := G) n) :=
  continuous_fst.sub ((continuous_shift n).comp continuous_snd)

lemma measurePreserving_shift {n : Fin d → ℤ} (hn : n ≠ 0) :
    MeasurePreserving (shift (G := G) n) (Measure.pi fun _ => μ) μ := by
  have h : (Measure.pi fun _ : Fin d => μ) univ = μ univ := by rw [measure_univ, measure_univ]
  exact (shift n).measurePreserving (continuous_shift n) (surjective_shift hn) h

lemma measurePreserving_position (n : Fin d → ℤ) : MeasurePreserving (position (G := G) n)
    (prodMeasure μ d) μ := by
  have h : prodMeasure μ d univ = μ univ := by rw [measure_univ, measure_univ]
  exact (position n).measurePreserving (continuous_position n) (fun a =>
      ⟨(a, 0), by simp [position]⟩) h

lemma measurePreserving_pair {n m : Fin d → ℤ} (h : n ≠ m) :
    MeasurePreserving ((position (G := G) n).prod (position m)) (prodMeasure μ d) (μ.prod μ) := by
  have hu : prodMeasure μ d univ = (μ.prod μ) univ := by rw [measure_univ, measure_univ]
  have hc : Continuous ((position (G := G) n).prod (position m)) :=
    (continuous_position n).prodMk (continuous_position m)
  refine ((position n).prod (position m)).measurePreserving hc ?_ hu
  rintro ⟨a, b⟩
  obtain ⟨u, hu⟩ := surjective_shift (G := G) (sub_ne_zero.mpr h.symm) (a - b)
  refine ⟨(a + shift n u, u), ?_⟩
  have h2 : shift (m - n) u = shift m u - shift n u := by
    simp [shift, sub_smul, Finset.sum_sub_distrib]
  have h3 : a + shift n u - shift m u = b := by
    have : shift m u - shift n u = a - b := by rw [← h2, hu]
    rw [add_sub_assoc, ← neg_sub (shift m u), this]; abel
  exact Prod.ext (by simp [position]) (by simpa [position] using h3)

/-- The indicator of `K` minus its mean. -/
def centered (K : Set G) (y : G) : ℝ := K.indicator 1 y - μ.real K

variable {μ} {K : Set G}

lemma centered_bound (y : G) : ‖centered μ K y‖ ≤ 1 := by
  have h1 : μ.real K ≤ 1 := measureReal_le_one
  have h0 : 0 ≤ μ.real K := measureReal_nonneg
  rw [Real.norm_eq_abs, abs_le]
  by_cases h : y ∈ K <;> simp only [centered, h, not_false_eq_true, indicator_of_mem,
    indicator_of_notMem, Pi.one_apply] <;> constructor <;> linarith

lemma measurable_centered (hK : MeasurableSet K) : Measurable (centered μ K) :=
  (measurable_one.indicator hK).sub_const _

lemma integral_centered (hK : MeasurableSet K) : ∫ y, centered μ K y ∂μ = 0 := by
  have i1 : Integrable (fun y => K.indicator (1 : G → ℝ) y) μ :=
    (integrable_const (1:ℝ)).indicator hK
  unfold centered
  rw [integral_sub i1 (integrable_const _), integral_indicator_one hK]; simp

lemma integral_centered_sq (hK : MeasurableSet K) : ∫ y, centered μ K y ^ 2 ∂μ ≤ μ.real K := by
  have e : ∀ y, centered μ K y ^ 2 = K.indicator 1 y - 2 * μ.real K * centered μ K y - μ.real K ^
      2 := by
    intro y; by_cases h : y ∈ K <;> simp [centered, h] <;> ring
  have i1 : Integrable (fun y => K.indicator (1 : G → ℝ) y) μ :=
    (integrable_const (1:ℝ)).indicator hK
  have i2 : Integrable (fun y => 2 * μ.real K * centered μ K y) μ :=
    (i1.sub (integrable_const _)).const_mul _
  have i3 : Integrable (fun y => K.indicator (1 : G → ℝ) y - 2 * μ.real K * centered μ K y) μ :=
    i1.sub i2
  simp_rw [e]
  rw [integral_sub i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
      integral_centered hK, integral_indicator_one hK]
  simp only [mul_zero, sub_zero, integral_const, probReal_univ, one_smul]
  have := sq_nonneg (μ.real K); linarith

lemma integrable_pair (hK : MeasurableSet K) (n m : Fin d → ℤ) :
    Integrable (fun p => centered μ K (position n p) * centered μ K (position m p))
        (prodMeasure μ d) := by
  refine Integrable.of_bound (C := 1) ?_ (.of_forall fun p => ?_)
  · exact (((measurable_centered hK).comp (continuous_position n).measurable).mul
      ((measurable_centered hK).comp (continuous_position m).measurable)).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_one₀ (centered_bound _) (norm_nonneg _) (centered_bound _)

lemma covariance_zero (hK : MeasurableSet K) {n m : Fin d → ℤ} (h : n ≠ m) :
    ∫ p, centered μ K (position n p) * centered μ K (position m p) ∂(prodMeasure μ d) = 0 := by
  have hm : Measurable fun q : G × G => centered μ K q.1 * centered μ K q.2 :=
    ((measurable_centered hK).comp measurable_fst).mul ((measurable_centered hK).comp
        measurable_snd)
  have e := integral_map (μ := prodMeasure μ d) (measurePreserving_pair μ h).measurable.aemeasurable
    (f := fun q : G × G => centered μ K q.1 * centered μ K q.2) hm.aestronglyMeasurable
  rw [(measurePreserving_pair μ h).map_eq, integral_prod_mul, integral_centered hK, zero_mul] at e
  exact e.symm

/-- **Variance.** The cross terms vanish. -/
theorem variance_eq (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) :
    ∫ p, (∑ n ∈ S, centered μ K (position n p)) ^ 2 ∂(prodMeasure μ d) ≤ S.card * μ.real K := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => integrable_pair hK n m]
  calc _ = ∑ n ∈ S, ∫ p, centered μ K (position n p) * centered μ K (position n p)
      ∂(prodMeasure μ d) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_finsetSum _ fun m _ => integrable_pair hK n m]
        exact Finset.sum_eq_single n (fun m _ h => covariance_zero hK h.symm) (fun h => absurd hn h)
    _ ≤ ∑ _n ∈ S, μ.real K := by
        refine Finset.sum_le_sum fun n _ => ?_
        have e := integral_map (μ := prodMeasure μ d) (measurePreserving_position μ
            n).measurable.aemeasurable
          (f := fun y => centered μ K y ^ 2) ((measurable_centered hK).pow_const
              2).aestronglyMeasurable
        rw [(measurePreserving_position μ n).map_eq] at e
        simp_rw [← sq]; rw [← e]; exact integral_centered_sq hK
    _ = _ := by simp

/-! ## From the variance to sets, for fixed `u` -/

/-- The squared error for fixed `u`. -/
def sqError (μ : Measure G) (K : Set G) (S : Finset (Fin d → ℤ)) (u : Fin d → G) : ℝ :=
  ∫ y, (∑ n ∈ S, centered μ K (y - shift n u)) ^ 2 ∂μ

lemma sqError_nonneg (S : Finset (Fin d → ℤ)) (u : Fin d → G) : 0 ≤ sqError μ K S u :=
  integral_nonneg fun _ => sq_nonneg _

lemma measurable_visits (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) (u : Fin d → G) :
    Measurable fun y => ∑ n ∈ S, centered μ K (y - shift n u) :=
  Finset.measurable_sum _ fun _ _ => (measurable_centered hK).comp (measurable_id.sub_const _)

lemma visits_bound (S : Finset (Fin d → ℤ)) (u : Fin d → G) (y : G) :
    ‖∑ n ∈ S, centered μ K (y - shift n u)‖ ≤ S.card := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum fun n (_ : n ∈ S) => centered_bound (μ := μ) (K := K)
      (y - shift n u)

lemma abs_integral_le_sqError (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) (u : Fin d → G) :
    ∫ y, |∑ n ∈ S, centered μ K (y - shift n u)| ∂μ ≤ √(sqError μ K S u) := by
  set g : G → ℝ := fun y => |∑ n ∈ S, centered μ K (y - shift n u)|
  have hg : MemLp g 2 μ := MemLp.of_bound (measurable_visits hK S u).abs.aestronglyMeasurable S.card
    (.of_forall fun y => by simpa [g] using visits_bound (μ := μ) (K := K) S u y)
  have h := ProbabilityTheory.variance_nonneg g μ
  rw [ProbabilityTheory.variance_eq_sub hg] at h
  refine Real.le_sqrt_of_sq_le ?_
  have e : ∫ y, (g ^ 2) y ∂μ = sqError μ K S u := by simp [g, sqError]
  linarith

/-- An upper bound for the number of visits, uniform in `x` and valid for every set `X`.
The set `Y` contains the translates of `K` centred at points of `X`. -/
theorem count_le (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) (u : Fin d → G)
    {X Y : Set G} [DecidablePred (· ∈ X)] (_hY : MeasurableSet Y)
    (hXY : ∀ z ∈ X, ∀ y, y - z ∈ K → y ∈ Y) (x : G) :
    μ.real K * (S.filter fun n => x + shift n u ∈ X).card ≤
      S.card * μ.real K * μ.real Y + √(sqError μ K S u) := by
  set g : G → ℝ := fun y => ∑ n ∈ S, centered μ K (y - shift n u)
  have gi : Integrable g μ := Integrable.of_bound (measurable_visits hK S u).aestronglyMeasurable
      S.card
    (.of_forall fun y => visits_bound S u y)
  have gx : Integrable (fun y => g (y - x)) μ := gi.comp_sub_right x
  have h1 : ∫ y in Y, g (y - x) ∂μ ≤ √(sqError μ K S u) := by
    calc _ ≤ ∫ y in Y, |g (y - x)| ∂μ := integral_mono gx.integrableOn gx.abs.integrableOn
            fun y => le_abs_self _
      _ ≤ ∫ y, |g (y - x)| ∂μ := setIntegral_le_integral gx.abs (.of_forall fun y => abs_nonneg _)
      _ = ∫ y, |g y| ∂μ := integral_sub_right_eq_self (fun y => |g y|) x
      _ ≤ _ := abs_integral_le_sqError hK S u
  have hs (n : Fin d → ℤ) : MeasurableSet {y : G | y - x - shift n u ∈ K} :=
    ((measurable_id.sub_const x).sub_const _) hK
  have hi (n : Fin d → ℤ) : Integrable (fun y => {y : G | y - x - shift n u ∈ K}.indicator
      (1 : G → ℝ) y) (μ.restrict Y) := (integrable_const (1:ℝ)).indicator (hs n)
  have hi' (n : Fin d → ℤ) : Integrable (fun y => {y : G | y - x - shift n u ∈ K}.indicator
      (1 : G → ℝ) y - μ.real K) (μ.restrict Y) := (hi n).sub (integrable_const _)
  have h2 : ∫ y in Y, g (y - x) ∂μ =
      ∑ n ∈ S, (μ.real ({y : G | y - x - shift n u ∈ K} ∩ Y) - μ.real K * μ.real Y) := by
    have e : ∀ y, g (y - x) = ∑ n ∈ S,
        ({y : G | y - x - shift n u ∈ K}.indicator (1 : G → ℝ) y - μ.real K) := fun y => by
      simp only [g, centered]; rfl
    simp_rw [e]
    rw [integral_finsetSum _ fun n _ => hi' n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_sub (hi n) (integrable_const _), integral_indicator_one (hs n)]
    simp [measureReal_restrict_apply (hs n), mul_comm]
  have h3 : ∀ n ∈ S.filter (fun n => x + shift n u ∈ X),
      μ.real K ≤ μ.real ({y : G | y - x - shift n u ∈ K} ∩ Y) := fun n hn => by
    have hx := (Finset.mem_filter.mp hn).2
    have e : {y : G | y - x - shift n u ∈ K} ∩ Y = (fun y => y - (x + shift n u)) ⁻¹' K := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, sub_sub]
      exact ⟨fun h => h.1, fun h => ⟨h, hXY _ hx y h⟩⟩
    rw [e, measureReal_def, measureReal_def,
      (measurePreserving_sub_right μ _).measure_preimage hK.nullMeasurableSet]
  have h4 : μ.real K * (S.filter fun n => x + shift n u ∈ X).card ≤
      ∑ n ∈ S, μ.real ({y : G | y - x - shift n u ∈ K} ∩ Y) := by
    calc _ = ∑ _n ∈ S.filter (fun n => x + shift n u ∈ X), μ.real K := by simp [mul_comm]
      _ ≤ ∑ n ∈ S.filter (fun n => x + shift n u ∈ X), _ := Finset.sum_le_sum h3
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => measureReal_nonneg
  rw [h2, Finset.sum_sub_distrib] at h1
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-! ## Almost every `u` -/

lemma integrable_visits (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) :
    Integrable (fun p : G × (Fin d → G) => (∑ n ∈ S, centered μ K (position n p)) ^ 2)
        (prodMeasure μ d) := by
  simp_rw [sq, Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => integrable_pair hK n m

lemma integrable_sqError (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) :
    Integrable (sqError μ K S) (Measure.pi fun _ : Fin d => μ) :=
        (integrable_visits hK S).integral_prod_right

lemma integral_sqError (hK : MeasurableSet K) (S : Finset (Fin d → ℤ)) :
    ∫ u, sqError μ K S u ∂(Measure.pi fun _ : Fin d => μ) ≤ S.card * μ.real K :=
  (integral_prod_symm _ (integrable_visits hK S)).symm.trans_le (variance_eq hK S)

/-- Borel–Cantelli in the form used here. -/
lemma ae_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (h0 : ∀ N ω, 0 ≤ f N ω) (hi : ∀ N, Integrable (f N) P) {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ N, ∫ ω, f N ω ∂P ≤ b N) : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ N, f N ω ≤ C := by
  have hm : ∀ N, AEMeasurable (fun ω => ENNReal.ofReal (f N ω)) P :=
    fun N => (hi N).aemeasurable.ennreal_ofReal
  have h1 : ∫⁻ ω, ∑' N, ENNReal.ofReal (f N ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top hb.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun N => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi N) (.of_forall (h0 N))]
    exact ENNReal.ofReal_le_ofReal (h N)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1] with ω hω
  refine ⟨(∑' N, ENNReal.ofReal (f N ω)).toReal, ENNReal.toReal_nonneg, fun N => ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp
    (ENNReal.le_tsum (f := fun N => ENNReal.ofReal (f N ω)) N)

/-- The cube `{0,…,N-1}^d`. -/
def cube (d N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico 0 (N : ℤ)

@[simp] lemma card_cube (d N : ℕ) : (cube d N).card = N ^ d := by simp [cube]

theorem ae_sqError_le {K : ℕ → Set G} (hK : ∀ N, MeasurableSet (K N)) (h0 : ∀ N, 0 < μ.real (K N)) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin d => μ), ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      sqError μ (K N) (cube d N) u ≤ C * (N : ℝ) ^ (d + 2) * μ.real (K N) := by
  have := ae_bounded (P := Measure.pi fun _ : Fin d => μ)
    (f := fun N u => sqError μ (K N) (cube d N) u / ((N : ℝ) ^ (d + 2) * μ.real (K N)))
    (fun N u => div_nonneg (sqError_nonneg _ _) (by positivity))
    (fun N => (integrable_sqError (hK N) _).div_const _)
    (b := fun N => 1 / (N : ℝ) ^ 2) (Real.summable_one_div_nat_pow.mpr one_lt_two) (fun N => by
      rw [integral_div]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      have hN' : (0:ℝ) < N := by exact_mod_cast hN
      have hv := h0 N
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := integral_sqError (μ := μ) (hK N) (cube d N)
      rw [card_cube] at this
      calc _ ≤ ((N ^ d : ℕ) * μ.real (K N)) * (N : ℝ) ^ 2 := by gcongr
        _ = _ := by push_cast; ring)
  filter_upwards [this] with u ⟨C, hC, h⟩
  refine ⟨C, hC, fun N hN => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hv := h0 N
  have := (div_le_iff₀ (by positivity)).mp (h N)
  linarith

/-! ## The torus `𝕋ᵏ` -/

section Torus
open Metric

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

/-- The torus, with the supremum metric. -/
abbrev T (k : ℕ) := Fin k → UnitAddCircle

local instance (k : ℕ) : (volume : Measure (T k)).IsAddHaarMeasure := by
  rw [volume_pi]; infer_instance

/-- The radius `1/(4 N^s)`. -/
def radius (s N : ℕ) : ℝ := 1 / (4 * (max N 1 : ℕ) ^ s)

lemma radius_pos (s N : ℕ) : 0 < radius s N := by
  have : (0:ℝ) < (max N 1 : ℕ) := by exact_mod_cast (lt_max_of_lt_right one_pos)
  unfold radius; positivity

lemma radius_le (s N : ℕ) : radius s N ≤ 1 / 4 := by
  have h : (1:ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_right N 1
  have := one_le_pow₀ h (n := s)
  unfold radius
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma volume_small_ball {k : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) :
    δ ^ k ≤ (volume : Measure (T k)).real (ball 0 δ) := by
  have h : (volume : Measure (T k)).real (closedBall 0 (δ / 2)) = δ ^ k := by
    rw [measureReal_def, volume_pi_closedBall _ (by positivity)]
    simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), min_eq_right (by linarith)]
    congr 1; ring
  rw [← h]
  exact measureReal_mono (closedBall_subset_ball (by linarith))

/-- **Uniform upper bound.** Almost every `u` works simultaneously for every set `X`, every
centre `x` and every `N ≥ 1`. -/
theorem ae_count_le {k s d : ℕ} (hd : s * k + 6 ≤ d) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin d => (volume : Measure (T k))), ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ (X : Set (T k)) [DecidablePred (· ∈ X)] (x : T k),
        (((cube d N).filter fun n => x + shift n u ∈ X).card : ℝ) ≤
          (N : ℝ) ^ d * (volume : Measure (T k)).real (thickening (radius s N) X)
            + C * ((N : ℝ) ^ d / (N : ℝ) ^ 2) := by
  have hv (N : ℕ) : 0 < (volume : Measure (T k)).real (ball 0 (radius s N)) :=
    (pow_pos (radius_pos s N) k).trans_le (volume_small_ball (radius_pos s N) (radius_le s N))
  filter_upwards [ae_sqError_le (d := d) (μ := (volume : Measure (T k)))
    (K := fun N => ball 0 (radius s N)) (fun N => measurableSet_ball) hv] with u ⟨C, hC, h⟩
  refine ⟨√(C * 4 ^ k), by positivity, fun N hN X _ x => ?_⟩
  set v := (volume : Measure (T k)).real (ball 0 (radius s N))
  have hv0 : 0 < v := hv N
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have h1 := count_le (μ := (volume : Measure (T k))) (K := ball 0 (radius s N)) measurableSet_ball
    (cube d N) u (X := X) (Y := thickening (radius s N) X) isOpen_thickening.measurableSet
    (fun z hz y hy => mem_thickening_iff.mpr ⟨z, hz, by simpa [dist_eq_norm] using hy⟩) x
  have hvr : 1 ≤ v * (4 ^ k * (N : ℝ) ^ (s * k)) := by
    have hr : radius s N = 1 / (4 * (N : ℝ) ^ s) := by unfold radius; rw [max_eq_left hN]
    have := volume_small_ball (k := k) (radius_pos s N) (radius_le s N)
    calc (1:ℝ) = radius s N ^ k * (4 ^ k * (N : ℝ) ^ (s * k)) := by
          rw [hr, div_pow, mul_pow, one_pow, ← pow_mul]; field_simp
      _ ≤ _ := by gcongr
  have h2 : √(sqError volume (ball 0 (radius s N)) (cube d N) u) ≤
      v * (√(C * 4 ^ k) * ((N : ℝ) ^ d / (N : ℝ) ^ 2)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (h N hN).trans ?_⟩
    have e : (v * (√(C * 4 ^ k) * ((N : ℝ) ^ d / (N : ℝ) ^ 2))) ^ 2 =
        C * v * (v * 4 ^ k * ((N : ℝ) ^ d / (N : ℝ) ^ 2) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [e]
    have h3 : (N : ℝ) ^ (d + 2) * (N : ℝ) ^ (s * k) ≤ ((N : ℝ) ^ d / (N : ℝ) ^ 2) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    calc C * (N : ℝ) ^ (d + 2) * v = C * v * ((N : ℝ) ^ (d + 2) * 1) := by ring
      _ ≤ C * v * ((N : ℝ) ^ (d + 2) * (v * (4 ^ k * (N : ℝ) ^ (s * k)))) := by gcongr
      _ = C * v * (v * 4 ^ k * ((N : ℝ) ^ (d + 2) * (N : ℝ) ^ (s * k))) := by ring
      _ ≤ _ := by gcongr
  rw [card_cube] at h1
  push_cast at h1
  refine le_of_mul_le_mul_left ?_ hv0
  calc _ ≤ _ := h1
    _ ≤ (N : ℝ) ^ d * v * volume.real (thickening (radius s N) X) +
        v * (√(C * 4 ^ k) * ((N : ℝ) ^ d / (N : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

lemma preconnected_ball {k : ℕ} (y : T k) {δ : ℝ} (h0 : 0 < δ) : IsPreconnected (ball y δ) := by
  rw [ball_pi _ h0]
  refine isPreconnected_univ_pi fun i => ?_
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (y i)
  have e : ball (y i) δ = (fun t : ℝ => (t : UnitAddCircle)) '' ball a δ := by
    ext b
    rw [mem_ball, dist_eq_norm, mem_image]
    constructor
    · intro h
      obtain ⟨m, hm, hm'⟩ := QuotientAddGroup.norm_lt_iff.mp h
      refine ⟨a + m, by simpa [dist_eq_norm] using hm', ?_⟩
      change ((a + m : ℝ) : UnitAddCircle) = b
      rw [AddCircle.coe_add]
      change (QuotientAddGroup.mk a : UnitAddCircle) + QuotientAddGroup.mk m = b
      rw [ha, hm]; abel
    · rintro ⟨t, ht, rfl⟩
      refine QuotientAddGroup.norm_lt_iff.mpr ⟨t - a, ?_, by simpa [dist_eq_norm] using ht⟩
      rw [← ha]; rfl
  rw [e]
  exact ((convex_ball a δ).isPreconnected).image _ (AddCircle.continuous_mk' 1).continuousOn

lemma thickening_inter_compl {k : ℕ} {X : Set (T k)} {δ : ℝ} (h0 : 0 < δ) :
    thickening δ X ∩ thickening δ Xᶜ ⊆ thickening δ (frontier X) := by
  rintro y ⟨h1, h2⟩
  obtain ⟨a, ha, hya⟩ := mem_thickening_iff.mp h1
  obtain ⟨b, hb, hyb⟩ := mem_thickening_iff.mp h2
  by_contra hy
  have hf : ∀ z ∈ ball y δ, z ∉ frontier X := fun z hz hz' =>
    hy (mem_thickening_iff.mpr ⟨z, hz', by rwa [dist_comm]⟩)
  have hc : ∀ z ∈ ball y δ, (z ∈ X → z ∈ interior X) ∧ (z ∉ X → z ∈ interior Xᶜ) := by
    intro z hz
    have := hf z hz
    rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and_or] at this
    rw [interior_compl]
    rw [closure_compl, mem_compl_iff, not_not] at this
    exact ⟨fun h => this.resolve_left fun h' => h' (subset_closure h),
      fun h => this.resolve_right fun h' => h (interior_subset h')⟩
  have ha' : a ∈ ball y δ := by rwa [mem_ball, dist_comm]
  have hb' : b ∈ ball y δ := by rwa [mem_ball, dist_comm]
  obtain ⟨z, _, hz1, hz2⟩ := preconnected_ball y h0 _ _ isOpen_interior isOpen_interior
    (fun z hz => by
      by_cases h : z ∈ X
      · exact Or.inl ((hc z hz).1 h)
      · exact Or.inr ((hc z hz).2 h)) ⟨a, ha', (hc a ha').1 ha⟩ ⟨b, hb', (hc b hb').2 hb⟩
  exact interior_subset hz2 (interior_subset hz1)

/-- **Lemma 2.1 of Marks–Unger**, with `ε = 1` and `d` large, on the torus. One `u` works for all
sets whose boundary satisfies the volume bound with an exponent `a ≥ 2/s`. -/
theorem ae_discrepancy_le {k s d : ℕ} (hd : s * k + 6 ≤ d) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin d => (volume : Measure (T k))),
      ∀ (X : Set (T k)) [DecidablePred (· ∈ X)], MeasurableSet X → ∀ a C₀ : ℝ, 2 ≤ s * a →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
          (volume : Measure (T k)).real (thickening δ (frontier X)) ≤ C₀ * δ ^ a) →
        ∃ M : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ x : T k,
          |(((cube d N).filter fun n => x + shift n u ∈ X).card : ℝ) -
            (N : ℝ) ^ d * (volume : Measure (T k)).real X| ≤ M * ((N : ℝ) ^ d / (N : ℝ) ^ 2) := by
  classical
  filter_upwards [ae_count_le (k := k) hd] with u ⟨C, hC, h⟩ X _ hX a C₀ hsa hb
  refine ⟨C₀ + C, fun N hN x => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hC₀ : 0 ≤ C₀ := by
    have := measureReal_nonneg.trans (hb (1/4) (by norm_num) le_rfl)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have ha0 : 0 ≤ a := by
    by_contra hneg
    have : (s:ℝ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  set β := (volume : Measure (T k)).real (thickening (radius s N) (frontier X))
  have hβ : β ≤ C₀ / (N : ℝ) ^ 2 := by
    refine (hb _ (radius_pos s N) (radius_le s N)).trans ?_
    have hr : radius s N ≤ (N : ℝ) ^ (-(s : ℝ)) := by
      unfold radius
      rw [max_eq_left hN, Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith [pow_pos hN0 s])
    calc C₀ * radius s N ^ a ≤ C₀ * ((N : ℝ) ^ (-(s : ℝ))) ^ a := by
          have := (radius_pos s N).le
          gcongr
      _ = C₀ * (N : ℝ) ^ (-(s * a)) := by rw [← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ C₀ * (N : ℝ) ^ (-(2:ℝ)) := by gcongr
      _ = _ := by rw [Real.rpow_neg hN0.le, div_eq_mul_inv]; norm_cast
  have key : ∀ Z : Set (T k), frontier Z = frontier X →
      (volume : Measure (T k)).real (thickening (radius s N) Z) ≤ volume.real Z + β := by
    intro Z hZ
    refine (measureReal_mono (s₂ := Z ∪ thickening (radius s N) (frontier X)) ?_).trans
      (measureReal_union_le _ _)
    intro y hy
    by_cases hyZ : y ∈ Z
    · exact Or.inl hyZ
    · refine Or.inr (hZ ▸ thickening_inter_compl (radius_pos s N) ⟨hy, ?_⟩)
      exact self_subset_thickening (radius_pos s N) _ hyZ
  have h1 := h N hN X x
  have h2 := h N hN Xᶜ x
  have k1 := key X rfl
  have k2 := key Xᶜ (frontier_compl X)
  have hcompl : (volume : Measure (T k)).real Xᶜ = 1 - volume.real X := probReal_compl_eq_one_sub hX
  have hsum : (((cube d N).filter fun n => x + shift n u ∈ X).card : ℝ) +
      ((cube d N).filter fun n => x + shift n u ∈ Xᶜ).card = (N : ℝ) ^ d := by
    have := Finset.card_filter_add_card_filter_not (s := cube d N) (fun n => x + shift n u ∈ X)
    rw [card_cube] at this
    exact_mod_cast this
  have hP : (0:ℝ) < (N : ℝ) ^ d := by positivity
  have hβ' : (N : ℝ) ^ d * β ≤ C₀ * ((N : ℝ) ^ d / (N : ℝ) ^ 2) := by
    calc _ ≤ (N : ℝ) ^ d * (C₀ / (N : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have m1 := mul_le_mul_of_nonneg_left k1 hP.le
  have m2 := mul_le_mul_of_nonneg_left k2 hP.le
  rw [hcompl] at m2
  rw [abs_le]
  constructor <;> nlinarith

/-- **Freeness.** For almost every `u` the action is free. -/
theorem ae_free {k d : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin d => (volume : Measure (T k))),
      ∀ n : Fin d → ℤ, n ≠ 0 → ∀ x : T k, x + shift n u ≠ x := by
  rw [ae_all_iff]
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h0 : (volume : Measure (T k)) {0} = 0 := measure_singleton _
  have h1 := (measurePreserving_shift (d := d) (volume : Measure (T k)) hn).measure_preimage
    (measurableSet_singleton 0).nullMeasurableSet
  rw [h0] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with u hu _ x hx
  exact hu (by simpa using hx)

end Torus

/-! ## A bounded measurable real flow (§4)

The formula is explicit: if `Sₙ` is the sum of `f` over the cube of side `2ⁿ`, then passing from
`Sₙ` to `Sₙ₊₁` is the divergence of a flow that moves along `2ⁿ` steps. -/

section RealFlow
open Finset

variable {d : ℕ} {X : Type*} [AddAction (Fin d → ℤ) X]

/-- The sum of `f` over the cube of side `2ⁿ` with corner `y`. -/
def cubeSum (f : X → ℝ) (n : ℕ) (y : X) : ℝ := ∑ h ∈ cube d (2 ^ n), f (h +ᵥ y)

lemma cubeSum_zero (f : X → ℝ) (y : X) : cubeSum (d := d) f 0 y = f y := by
  have : cube d (2 ^ 0) = {0} := by
    ext h; simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · intro H; ext i; have := H i; simp at this ⊢; omega
    · rintro rfl i; simp
  rw [cubeSum, this]; simp

lemma cubeSum_succ (f : X → ℝ) (n : ℕ) (y : X) :
    cubeSum (d := d) f (n + 1) y =
      ∑ ε ∈ cube d 2, cubeSum (d := d) f n (((2:ℤ) ^ n • ε) +ᵥ y) := by
  simp only [cubeSum]
  rw [← Finset.sum_product']
  have h2 : (0:ℤ) < 2 ^ n := by positivity
  symm
  refine Finset.sum_nbij' (fun p => p.2 + (2:ℤ) ^ n • p.1)
    (fun h => (fun i => h i / 2 ^ n, fun i => h i % 2 ^ n)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ε, h⟩ H
    simp only [Finset.mem_product, cube, Fintype.mem_piFinset, Finset.mem_Ico] at H ⊢
    intro i
    have a := H.1 i; have b := H.2 i
    push_cast at a b ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    constructor <;> nlinarith
  · intro h H
    simp only [Finset.mem_product, cube, Fintype.mem_piFinset, Finset.mem_Ico] at H ⊢
    push_cast at H ⊢
    refine ⟨fun i => ⟨Int.ediv_nonneg (H i).1 h2.le, ?_⟩,
      fun i => ⟨Int.emod_nonneg _ h2.ne', Int.emod_lt_of_pos _ h2⟩⟩
    exact Int.ediv_lt_of_lt_mul h2 (by have := (H i).2; rw [pow_succ] at this; linarith)
  · rintro ⟨ε, h⟩ H
    simp only [Finset.mem_product, cube, Fintype.mem_piFinset, Finset.mem_Ico] at H
    push_cast at H
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Int.add_mul_ediv_left _ _ h2.ne', Int.ediv_eq_zero_of_lt (H.2 i).1 (H.2 i).2, zero_add]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (H.2 i).1 (H.2 i).2]
  · intro h _
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Int.emod_add_mul_ediv _ _
  · rintro ⟨ε, h⟩ _
    simp [add_vadd]

/-- The average over the cube of side `2ⁿ`. -/
def cubeMean (f : X → ℝ) (n : ℕ) (y : X) : ℝ := cubeSum (d := d) f n y / (2 ^ d) ^ n

/-- Stage `n` of the flow in the direction `ε`. -/
def stage (f : X → ℝ) (n : ℕ) (ε : Fin d → ℤ) (y : X) : ℝ :=
  (∑ i ∈ range (2 ^ n), cubeMean (d := d) f n (((i:ℤ) • ε) +ᵥ y)) / 2 ^ d

lemma stage_sub (f : X → ℝ) (n : ℕ) (ε : Fin d → ℤ) (y : X) :
    stage f n ε y - stage f n ε (ε +ᵥ y) =
      (cubeMean (d := d) f n y - cubeMean (d := d) f n (((2:ℤ) ^ n • ε) +ᵥ y)) / 2 ^ d := by
  unfold stage
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub' (fun i : ℕ => cubeMean (d := d) f n (((i:ℤ) • ε) +ᵥ y)) (2 ^ n)
  simp only [Nat.cast_zero, zero_smul, zero_vadd, Nat.cast_pow, Nat.cast_ofNat] at this
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vadd_vadd]
  congr 3
  push_cast; rw [add_smul, one_smul]

lemma stage_div (f : X → ℝ) (n : ℕ) (y : X) :
    ∑ ε ∈ cube d 2, (stage f n ε y - stage f n ε (ε +ᵥ y)) =
      cubeMean (d := d) f n y - cubeMean (d := d) f (n + 1) y := by
  simp_rw [stage_sub]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, card_cube, nsmul_eq_mul]
  have : ∑ ε ∈ cube d 2, cubeMean (d := d) f n (((2:ℤ) ^ n • ε) +ᵥ y) =
      2 ^ d * cubeMean (d := d) f (n + 1) y := by
    unfold cubeMean
    rw [← Finset.sum_div, ← cubeSum_succ, pow_succ]
    field_simp
  rw [this]; push_cast; field_simp

/-- **Lemma 4.2.** If the sums over cubes of side `2ⁿ` are bounded by `Φ n` with
`∑ Φ n / 2^{n(d-1)} < ∞`, there is a bounded measurable real flow with divergence `f`. -/
theorem exists_real_flow [MeasurableSpace X] (hact : ∀ g : Fin d → ℤ, Measurable fun x : X =>
    g +ᵥ x)
    {f : X → ℝ} (hf : Measurable f) {Φ : ℕ → ℝ} (hΦ : ∀ n y, |cubeSum (d := d) f n y| ≤ Φ n)
    (hs : Summable fun n => Φ n * 2 ^ n / (2 ^ d) ^ n) :
    ∃ (φ : (Fin d → ℤ) → X → ℝ) (c : ℝ), (∀ ε, Measurable (φ ε)) ∧ (∀ ε y, |φ ε y| ≤ c) ∧
      ∀ y, f y = ∑ ε ∈ cube d 2, (φ ε y - φ ε (ε +ᵥ y)) := by
  have hp : ∀ n y, |cubeMean (d := d) f n y| ≤ Φ n / (2 ^ d) ^ n := fun n y => by
    unfold cubeMean
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (2 ^ d) ^ n)]
    gcongr; exact hΦ n y
  have he : ∀ n ε y, |stage f n ε y| ≤ Φ n * 2 ^ n / (2 ^ d) ^ n / 2 ^ d := fun n ε y => by
    unfold stage
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ d)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hp n _).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; apply le_of_eq; ring
  have hs' := hs.div_const (2 ^ d)
  have hsum : ∀ ε y, Summable fun n => stage f n ε y := fun ε y =>
    Summable.of_norm_bounded hs' fun n => he n ε y
  have hms : ∀ n, Measurable (cubeSum (d := d) f n) := fun n =>
    Finset.measurable_sum _ fun h _ => hf.comp (hact h)
  have hme : ∀ n ε, Measurable (stage (d := d) f n ε) := fun n ε =>
    (Finset.measurable_sum _ fun i _ => ((hms n).div_const _).comp (hact _)).div_const _
  refine ⟨fun ε y => ∑' n, stage f n ε y, ∑' n, Φ n * 2 ^ n / (2 ^ d) ^ n / 2 ^ d, fun ε => ?_,
    fun ε y => ?_, fun y => ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun N y => ∑ n ∈ range N, stage f n ε y)
      (fun N => Finset.measurable_sum _ fun n _ => hme n ε) ?_
    exact tendsto_pi_nhds.mpr fun y => (hsum ε y).hasSum.tendsto_sum_nat
  · exact tsum_of_norm_bounded (f := fun n => stage f n ε y) hs'.hasSum fun n => he n ε y
  · have h1 : HasSum (fun n => ∑ ε ∈ cube d 2, (stage f n ε y - stage f n ε (ε +ᵥ y)))
        (∑ ε ∈ cube d 2, (∑' n, stage f n ε y - ∑' n, stage f n ε (ε +ᵥ y))) :=
      hasSum_sum fun ε _ => (hsum ε y).hasSum.sub (hsum ε _).hasSum
    simp_rw [stage_div] at h1
    have h2 := h1.tendsto_sum_nat
    simp_rw [Finset.sum_range_sub'] at h2
    have h3 : Filter.Tendsto (fun n => cubeMean (d := d) f n y) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) hs.tendsto_atTop_zero
      refine (hp n y).trans ?_
      have h0 : 0 ≤ Φ n := (abs_nonneg _).trans (hΦ n y)
      gcongr
      exact le_mul_of_one_le_right h0 (one_le_pow₀ one_le_two)
    have h4 := (tendsto_const_nhds (x := cubeMean (d := d) f 0 y)).sub h3
    have := tendsto_nhds_unique h2 h4
    rw [this]; simp [cubeMean, cubeSum_zero]

end RealFlow

section TorusFlow
open Metric
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
local instance (k : ℕ) : (volume : Measure (T k)).IsAddHaarMeasure := by
  rw [volume_pi]; infer_instance

/-- **Discrepancy and real flow together.** For almost every `u`, if `A` and `B` have equal measure
and small boundary, then `1_A - 1_B` is the divergence of a bounded Borel real flow. -/
theorem ae_exists_real_flow {k s d : ℕ} (hd : s * k + 6 ≤ d) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin d => (volume : Measure (T k))),
      ∀ (A B : Set (T k)), MeasurableSet A → MeasurableSet B →
        (volume : Measure (T k)).real A = volume.real B → ∀ a C₀ : ℝ, 2 ≤ s * a →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
          (volume : Measure (T k)).real (thickening δ (frontier A)) ≤ C₀ * δ ^ a) →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
          (volume : Measure (T k)).real (thickening δ (frontier B)) ≤ C₀ * δ ^ a) →
        ∃ (φ : (Fin d → ℤ) → T k → ℝ) (c : ℝ), (∀ ε, Measurable (φ ε)) ∧
          (∀ ε y, |φ ε y| ≤ c) ∧ ∀ y, A.indicator 1 y - B.indicator 1 y =
            ∑ ε ∈ cube d 2, (φ ε y - φ ε (y + shift ε u)) := by
  classical
  filter_upwards [ae_discrepancy_le (k := k) hd] with u h A B hA hB hAB a C₀ hsa bA bB
  obtain ⟨M₁, h1⟩ := h A hA a C₀ hsa bA
  obtain ⟨M₂, h2⟩ := h B hB a C₀ hsa bB
  let : AddAction (Fin d → ℤ) (T k) :=
    { vadd := fun n y => y + shift n u
      zero_vadd := fun y => by change y + shift 0 u = y; simp [shift]
      add_vadd := fun n m y => by
        change y + shift (n + m) u = y + shift m u + shift n u
        simp only [shift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
        abel }
  have hact : ∀ (n : Fin d → ℤ) (y : T k), n +ᵥ y = y + shift n u := fun _ _ => rfl
  have hcount : ∀ (X : Set (T k)) (n : ℕ) (y : T k),
      ∑ m ∈ cube d (2 ^ n), X.indicator (1 : T k → ℝ) (y + shift m u) =
        (((cube d (2 ^ n)).filter fun m => y + shift m u ∈ X).card : ℝ) := fun X n y => by
    simp [Set.indicator_apply]
  have := exists_real_flow (d := d) (X := T k) (fun g => by
      simp_rw [hact]; exact measurable_id.add_const _)
    (f := fun y => A.indicator 1 y - B.indicator 1 y)
    ((measurable_one.indicator hA).sub (measurable_one.indicator hB))
    (Φ := fun n => (M₁ + M₂) * ((2 ^ n) ^ d / (2 ^ n) ^ 2)) (fun n y => by
      have k1 := h1 (2 ^ n) Nat.one_le_two_pow y
      have k2 := h2 (2 ^ n) Nat.one_le_two_pow y
      unfold cubeSum
      simp_rw [hact]
      rw [Finset.sum_sub_distrib, hcount, hcount]
      rw [hAB] at k1
      push_cast at k1 k2
      rw [abs_le] at k1 k2 ⊢
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]) (by
      have e : (fun n : ℕ => (M₁ + M₂) * (((2:ℝ) ^ n) ^ d / (2 ^ n) ^ 2) * 2 ^ n / (2 ^ d) ^ n) =
          fun n => (M₁ + M₂) * (1 / 2) ^ n := by
        funext n
        rw [← pow_mul, ← pow_mul 2 d n, mul_comm d n, one_div, inv_pow]
        field_simp
      rw [e]
      exact summable_geometric_two.mul_left _)
  simpa only [hact] using this

end TorusFlow

end MarksUnger
