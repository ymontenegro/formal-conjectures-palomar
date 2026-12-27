/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Basic

/-!
# Transference between `ℝᵏ` and the torus

For large `R`, the map `q x = (xᵢ/R mod 1)ᵢ` sends `A ∪ B` into the box `|xᵢ/R| ≤ 1/8`. There `q` is
injective, multiplies volumes by a constant and sends boundaries to boundaries; a translation of the
torus between points of `q '' A` and `q '' B` lifts to a single translation of `ℝᵏ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Pointwise
namespace MarksUnger

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

variable {k : ℕ}

local notation "E" k => EuclideanSpace ℝ (Fin k)

/-- The scaled projection to the torus. -/
def toTorus (R : ℝ) (x : E k) : T k := fun i => ((x i / R : ℝ) : UnitAddCircle)

lemma continuous_toTorus (R : ℝ) : Continuous (toTorus (k := k) R) := by
  refine continuous_pi fun i => (AddCircle.continuous_mk' 1).comp ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).div_const R

lemma abs_coord (x : E k) (i : Fin k) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

lemma norm_le_of_coord {x : E k} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |x i| ≤ M) : ‖x‖ ≤ k * M := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin k, M ^ 2 := by
        gcongr with i; exact h i
    _ = k * M ^ 2 := by simp
    _ ≤ (k * M) ^ 2 := by
        have : (k:ℝ) ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
        nlinarith [sq_nonneg M]

/-- The points whose scaled image lies in `(-1/2, 1/2]ᵏ`. -/
def fundBox (k : ℕ) (R : ℝ) : Set (E k) := {x | ∀ i, x i / R ∈ Ioc (-(1/2):ℝ) (1/2)}

lemma measurableSet_fundBox (R : ℝ) : MeasurableSet (fundBox k R) := by
  have : fundBox k R = ⋂ i, (fun x : E k => x i / R) ⁻¹' Ioc (-(1/2):ℝ) (1/2) := by
    ext x; simp [fundBox]
  rw [this]
  exact .iInter fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).div_const R).measurable measurableSet_Ioc

lemma eq_of_coe_eq {x y : ℝ} (h : (x : UnitAddCircle) = y) (hlt : |x - y| < 1) : x = y := by
  have h0 : ((x - y : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h0
  simp only [zsmul_eq_mul, mul_one] at hn
  rw [← hn] at hlt
  have : n = 0 := by
    have : |n| < 1 := by exact_mod_cast hlt
    simpa using Int.abs_lt_one_iff.mp this
  rw [this] at hn; simp at hn; linarith

lemma injOn_toTorus {R : ℝ} (hR : 0 < R) : InjOn (toTorus (k := k) R) (fundBox k R) := by
  intro x hx y hy h
  ext i
  have h1 := hx i; have h2 := hy i
  have := eq_of_coe_eq (congrFun h i) (by
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  field_simp at this; exact this

/-- `q` multiplies volumes by `R^{-k}` inside the fundamental box. -/
lemma volume_toTorus {R : ℝ} (hR : 0 < R) {S : Set (E k)} (hS : MeasurableSet S)
    (hsub : S ⊆ fundBox k R) :
    MeasurableSet (toTorus R '' S) ∧
      (volume : Measure (T k)) (toTorus R '' S) = ENNReal.ofReal |(R⁻¹) ^ k| * volume S := by
  have hm : MeasurableSet (toTorus R '' S) :=
    hS.image_of_continuousOn_injOn (continuous_toTorus R).continuousOn ((injOn_toTorus hR).mono
        hsub)
  refine ⟨hm, ?_⟩
  have h1 : MeasurePreserving (fun (y : Fin k → ℝ) i => ((y i : ℝ) : UnitAddCircle))
      (volume.restrict (univ.pi fun _ => Ioc (-(1/2):ℝ) (-(1/2) + 1))) volume := by
    have := measurePreserving_pi (fun _ : Fin k => volume.restrict (Ioc (-(1/2):ℝ) (-(1/2) + 1)))
      (fun _ => (volume : Measure UnitAddCircle)) fun _ => UnitAddCircle.measurePreserving_mk _
    rwa [← Measure.restrict_pi_pi] at this
  rw [← h1.measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply (h1.measurable hm)]
  have e : (fun (y : Fin k → ℝ) i => ((y i : ℝ) : UnitAddCircle)) ⁻¹' (toTorus R '' S) ∩
      (univ.pi fun _ => Ioc (-(1/2):ℝ) (-(1/2) + 1)) =
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)) ⁻¹' (R⁻¹ • S) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_univ_pi, Set.mem_smul_set]
    constructor
    · rintro ⟨⟨x, hx, hxy⟩, hy⟩
      refine ⟨x, hx, ?_⟩
      ext i
      have h2 := hsub hx i; have h3 := hy i
      have := eq_of_coe_eq (congrFun hxy i) (by
        rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2])
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← div_eq_inv_mul, this]; rfl
    · rintro ⟨x, hx, hxy⟩
      have hi : ∀ i, y i = x i / R := fun i => by
        have := congrArg (fun z : E k => z i) hxy
        simp only [PiLp.smul_apply, smul_eq_mul] at this
        rw [div_eq_inv_mul, this]; rfl
      refine ⟨⟨x, hx, funext fun i => ?_⟩, fun i => ?_⟩
      · simp only [toTorus, hi]
      · have := hsub hx i; rw [hi]; constructor <;> linarith [this.1, this.2]
  have h2 : volume ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) ⁻¹' (R⁻¹ • S)) = volume (R⁻¹ • S) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm.measure_preimage_equiv
        _
  rw [e, h2, Measure.addHaar_smul]
  simp

/-- The boundary of the image comes from the boundary. -/
lemma frontier_toTorus {R : ℝ} (hR : 0 < R) {A : Set (E k)} (bA : Bornology.IsBounded A) :
    frontier (toTorus R '' A) ⊆ toTorus R '' frontier A := by
  have ho : IsOpenMap (toTorus (k := k) R) := by
    have h1 : IsOpenMap fun (y : Fin k → ℝ) i => ((y i : ℝ) : UnitAddCircle) :=
      IsOpenMap.piMap (f := fun _ (t : ℝ) => (t : UnitAddCircle))
        (fun _ => QuotientAddGroup.isOpenMap_coe) (by simp)
    have h2 : IsOpenMap fun (x : E k) => (R⁻¹ • x) := isOpenMap_smul₀ (inv_ne_zero hR.ne')
    have h3 : IsOpenMap (WithLp.ofLp : (E k) → Fin k → ℝ) :=
      (PiLp.homeomorph 2 fun _ : Fin k => ℝ).isOpenMap
    have e : toTorus (k := k) R = (fun (y : Fin k → ℝ) i => ((y i : ℝ) : UnitAddCircle)) ∘
        WithLp.ofLp ∘ fun x : E k => R⁻¹ • x := by
      funext x i; simp [toTorus, div_eq_inv_mul]
    rw [e]; exact h1.comp (h3.comp h2)
  intro y hy
  have hc : IsClosed (toTorus R '' closure A) :=
    (bA.isCompact_closure.image (continuous_toTorus R)).isClosed
  obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure) hc hy.1
  refine ⟨x, ⟨hx, fun hi => hy.2 ?_⟩, rfl⟩
  exact interior_maximal (image_mono interior_subset) (ho _ isOpen_interior) ⟨x, hi, rfl⟩

/-- The `δ`-thickening of the boundary in the torus comes from a comparable one in `ℝᵏ`. -/
lemma thickening_toTorus {R r : ℝ} (hR : 0 < R) (hr : r / R ≤ 1 / 8) (hk : 1 ≤ k)
    {A : Set (E k)} (bA : A ⊆ Metric.closedBall 0 r) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) :
    Metric.thickening δ (frontier (toTorus R '' A)) ⊆
      toTorus R '' (Metric.thickening (2 * k * R * δ) (frontier A) ∩ fundBox k R) := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
  obtain ⟨f, hf, rfl⟩ := frontier_toTorus hR (Metric.isBounded_closedBall.subset bA) hw
  have hfr : ‖f‖ ≤ r := by
    simpa using closure_minimal bA Metric.isClosed_closedBall hf.1
  have ht : ∀ i, ∃ t : ℝ, |t| < δ ∧ (t : UnitAddCircle) = z i - toTorus R f i := fun i => by
    have h2 : ‖z i - toTorus R f i‖ < δ := by
      rw [← dist_eq_norm]; exact (dist_le_pi_dist z _ i).trans_lt hzw
    obtain ⟨t, h3, h4⟩ := QuotientAddGroup.norm_lt_iff.mp h2
    exact ⟨t, by simpa using h4, h3⟩
  choose t t1 t2 using ht
  let x : E k := WithLp.toLp 2 fun i => f i + R * t i
  have hx : ∀ i, x i = f i + R * t i := fun i => rfl
  have hxR : ∀ i, x i / R = f i / R + t i := fun i => by rw [hx]; field_simp
  refine ⟨x, ⟨Metric.mem_thickening_iff.mpr ⟨f, hf, ?_⟩, fun i => ?_⟩, funext fun i => ?_⟩
  · rw [dist_eq_norm]
    have h3 : ‖x - f‖ ≤ k * (R * δ) := norm_le_of_coord (by positivity) fun i => by
      have : (x - f) i = R * t i := by simp [hx]
      rw [this, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left (t1 i).le hR.le
    have h4 : (0:ℝ) < k * (R * δ) := by
      have : (0:ℝ) < k := by exact_mod_cast hk
      positivity
    linarith
  · have h3 : |f i / R| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos hR]
      exact (div_le_div_of_nonneg_right ((abs_coord f i).trans hfr) hR.le).trans hr
    have h4 := abs_le.mp h3; have h5 := abs_lt.mp (t1 i)
    rw [hxR]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  · change ((x i / R : ℝ) : UnitAddCircle) = z i
    rw [hxR, AddCircle.coe_add, t2]
    change toTorus R f i + (z i - toTorus R f i) = z i
    abel

/-- The bound for the boundary of one set in the torus. -/
lemma exists_torus_bound {R r : ℝ} (hR : 0 < R) (hr : r / R ≤ 1 / 8) (hk : 1 ≤ k)
    {A : Set (E k)} (bA : A ⊆ Metric.closedBall 0 r) (dA : upperMinkowskiDim (frontier A) < k) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      (volume : Measure (T k)).real (Metric.thickening δ (frontier (toTorus R '' A))) ≤ C * δ ^ a :=
          by
  obtain ⟨a, ha, h⟩ := exists_volume_bound dA
  obtain ⟨δ₀, hδ₀, h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp h
  have hD : (0:ℝ) < 2 * k * R := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    positivity
  set D : ℝ := 2 * k * R
  set c : ℝ := |(R⁻¹) ^ k|
  refine ⟨a, max (c * D ^ a) ((δ₀ / D) ^ (-a)), ha, le_max_of_le_left (by positivity),
    fun δ h0 h1 => ?_⟩
  have hδa : 0 < δ ^ a := Real.rpow_pos_of_pos h0 a
  by_cases hs : D * δ < δ₀
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hδa.le)
    have hS : MeasurableSet (Metric.thickening (D * δ) (frontier A) ∩ fundBox k R) :=
      Metric.isOpen_thickening.measurableSet.inter (measurableSet_fundBox R)
    have k1 := (volume_toTorus hR hS inter_subset_right).2
    have k2 := h (x := D * δ) ⟨by positivity, hs⟩
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc (volume : Measure (T k)) (Metric.thickening δ (frontier (toTorus R '' A)))
        ≤ volume (toTorus R '' (Metric.thickening (D * δ) (frontier A) ∩ fundBox k R)) :=
          measure_mono (thickening_toTorus hR hr hk bA h0 h1)
      _ = ENNReal.ofReal c * volume (Metric.thickening (D * δ) (frontier A) ∩ fundBox k R) := k1
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal ((D * δ) ^ a) := by
          gcongr; exact (measure_mono inter_subset_left).trans k2
      _ = ENNReal.ofReal (c * D ^ a * δ ^ a) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _), Real.mul_rpow hD.le h0.le, mul_assoc]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hδa.le)
    have h2 : δ₀ / D ≤ δ := by rw [div_le_iff₀ hD]; linarith [not_lt.mp hs]
    have h3 : 0 < δ₀ / D := div_pos hδ₀ hD
    calc _ ≤ (1:ℝ) := measureReal_le_one
      _ = (δ₀ / D) ^ (-a) * (δ₀ / D) ^ a := by rw [← Real.rpow_add h3]; simp
      _ ≤ _ := by gcongr

/-- **Transference.** From `ℝᵏ` to the torus and back. -/
theorem transference {k : ℕ} (hk : 1 ≤ k) {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B)
    (hAB : volume A = volume B) (hpos : 0 < volume A)
    (dA : upperMinkowskiDim (frontier A) < k) (dB : upperMinkowskiDim (frontier B) < k) :
    ∃ (A' B' : Set (T k)) (a C₀ : ℝ), MeasurableSet A' ∧ MeasurableSet B' ∧
      (volume : Measure (T k)).real A' = volume.real B' ∧
      0 < (volume : Measure (T k)).real A' ∧ 0 < a ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        (volume : Measure (T k)).real (Metric.thickening δ (frontier A')) ≤ C₀ * δ ^ a) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        (volume : Measure (T k)).real (Metric.thickening δ (frontier B')) ≤ C₀ * δ ^ a) ∧
      ∀ (S : Finset (T k)) (τ : T k → T k), Measurable τ → (∀ y ∈ A', τ y ∈ S) →
        BijOn (fun y => y + τ y) A' B' → BorelEquidecomposable A B := by
  classical
  obtain ⟨r₀, hr₀⟩ := (bA.union bB).subset_closedBall 0
  set r := max r₀ 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hAr : A ⊆ Metric.closedBall 0 r := fun x hx =>
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hr₀ (Or.inl hx))
  have hBr : B ⊆ Metric.closedBall 0 r := fun x hx =>
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hr₀ (Or.inr hx))
  set R := 8 * r
  have hR : 0 < R := by positivity
  have hr : r / R ≤ 1 / 8 := by simp only [R]; rw [div_le_iff₀ (by positivity)]; linarith
  have coord : ∀ x ∈ Metric.closedBall (0 : E k) r, ∀ i, |x i / R| ≤ 1 / 8 := fun x hx i => by
    rw [abs_div, abs_of_pos hR]
    exact (div_le_div_of_nonneg_right ((abs_coord x i).trans (by simpa using hx)) hR.le).trans hr
  have hsub : Metric.closedBall (0 : E k) r ⊆ fundBox k R := fun x hx i => by
    have := abs_le.mp (coord x hx i); constructor <;> linarith [this.1, this.2]
  obtain ⟨mA, vA⟩ := volume_toTorus hR hA (hAr.trans hsub)
  obtain ⟨mB, vB⟩ := volume_toTorus hR hB (hBr.trans hsub)
  obtain ⟨a₁, C₁, p1, q1, b1⟩ := exists_torus_bound hR hr hk hAr dA
  obtain ⟨a₂, C₂, p2, q2, b2⟩ := exists_torus_bound hR hr hk hBr dB
  have combine : ∀ (a' C' : ℝ), min a₁ a₂ ≤ a' → C' ≤ max C₁ C₂ → 0 ≤ C' → ∀ δ : ℝ, 0 < δ →
      δ ≤ 1 / 4 → C' * δ ^ a' ≤ max C₁ C₂ * δ ^ min a₁ a₂ := fun a' C' h1 h2 h3 δ h4 h5 =>
    mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_ge h4 (by linarith) h1) (by positivity)
      (h3.trans h2)
  refine ⟨toTorus R '' A, toTorus R '' B, min a₁ a₂, max C₁ C₂, mA, mB, ?_, ?_, lt_min p1 p2,
    fun δ h0 h1 => (b1 δ h0 h1).trans
      (combine _ _ (min_le_left _ _) (le_max_left _ _) q1 δ h0 h1),
    fun δ h0 h1 => (b2 δ h0 h1).trans
      (combine _ _ (min_le_right _ _) (le_max_right _ _) q2 δ h0 h1), ?_⟩
  · rw [measureReal_def, measureReal_def, vA, vB, hAB]
  · rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [vA]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos.ne'
  · intro S τ hτ hS hbij
    -- the translation of `ℝᵏ` lifting `s`
    let v : T k → E k := fun s => WithLp.toLp 2 fun i =>
      R * ((AddCircle.equivIoc 1 (-(1/2):ℝ) (s i) : ℝ))
    have lift_eq : ∀ x ∈ Metric.closedBall (0 : E k) r, ∀ x' ∈ Metric.closedBall (0 : E k) r,
        ∀ s, toTorus R x + s = toTorus R x' → v s + x = x' := by
      intro x hx x' hx' s hs
      ext i
      let l : ℝ := AddCircle.equivIoc 1 (-(1/2):ℝ) (s i)
      have hl : l ∈ Ioc (-(1/2):ℝ) (-(1/2) + 1) := (AddCircle.equivIoc 1 (-(1/2):ℝ) (s i)).2
      have hls : (l : UnitAddCircle) = s i := (AddCircle.equivIoc 1 (-(1/2):ℝ)).symm_apply_apply _
      have h1 := abs_le.mp (coord x hx i); have h2 := abs_le.mp (coord x' hx' i)
      have h3 : ((x i / R + l : ℝ) : UnitAddCircle) = (x' i / R : ℝ) := by
        rw [AddCircle.coe_add, hls]; exact congrFun hs i
      have h4 := eq_of_coe_eq h3 (by
        rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hl.1, hl.2])
      change R * l + x i = x' i
      field_simp at h4; linarith
    have step : ∀ x ∈ A, v (τ (toTorus R x)) + x ∈ B ∧
        toTorus R (v (τ (toTorus R x)) + x) = toTorus R x + τ (toTorus R x) := fun x hx => by
      obtain ⟨x', hx', e⟩ := hbij.mapsTo (mem_image_of_mem _ hx)
      have := lift_eq x (hAr hx) x' (hBr hx') _ e.symm
      rw [this]; exact ⟨hx', e⟩
    let P : T k → Set (E k) := fun s => A ∩ (fun x => τ (toTorus R x)) ⁻¹' {s}
    let e := S.equivFin
    refine ⟨S.card, fun j => P (e.symm j), fun j => v (e.symm j), fun j => ?_, ?_, ?_, ?_, ?_⟩
    · exact hA.inter ((hτ.comp (continuous_toTorus R).measurable) (measurableSet_singleton _))
    · intro i j hij
      refine Set.disjoint_left.mpr fun x h1 h2 => hij ?_
      exact e.symm.injective (Subtype.ext (h1.2.symm.trans h2.2))
    · ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j, h⟩; exact h.1
      · intro hx
        exact ⟨e ⟨_, hS _ (mem_image_of_mem _ hx)⟩, hx, by simp⟩
    · intro i j hij
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      apply hij
      have ex : τ (toTorus R x) = e.symm i := hx.2
      have ey : τ (toTorus R y) = e.symm j := hy.2
      have h1 := (step x hx.1).2; have h2 := (step y hy.1).2
      simp only at hxy
      rw [ex] at h1; rw [ey, hxy, h1, ← ex, ← ey] at h2
      have h3 := hbij.injOn (mem_image_of_mem _ hx.1) (mem_image_of_mem _ hy.1) h2
      exact e.symm.injective (Subtype.ext (by rw [← ex, ← ey, h3]))
    · ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j, x, hx, rfl⟩
        have := (step x hx.1).1
        rwa [show τ (toTorus R x) = e.symm j from hx.2] at this
      · intro hz
        obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hbij.surjOn (mem_image_of_mem _ hz)
        refine ⟨e ⟨_, hS _ (mem_image_of_mem _ hx)⟩, x, ⟨hx, by simp⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact lift_eq x (hAr hx) z (hBr hz) _ h

end MarksUnger
