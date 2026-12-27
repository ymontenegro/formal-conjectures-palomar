/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Basic
public import BorelCircleSquaring.Cover
public import BorelCircleSquaring.IntegralFlow
public import BorelCircleSquaring.Cells
public import BorelCircleSquaring.Transference

/-!
# The theorem on the torus and convex boundaries

The assembly of the previous modules on the torus, and the dimension of the boundary of a bounded
convex set.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
namespace MarksUnger

/-- The flow of `ae_exists_real_flow`, given on the steps `{0,1}ᵈ`, as an antisymmetric flow. -/
lemma exists_antisymm_flow {d : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]
    (hact : MeasurableAction d X) {φ : (Fin d → ℤ) → X → ℝ} {c : ℝ} (hφ : ∀ g, Measurable (φ g))
    (hc : ∀ g x, |φ g x| ≤ c) :
    ∃ θ : (Fin d → ℤ) → X → ℝ, (∀ g, Measurable (θ g)) ∧ Antisymm θ ∧
      (∀ g x, |θ g x| ≤ 2 * c) ∧
      ∀ x, divergence θ x = ∑ ε ∈ cube d 2, (φ ε x - φ ε (ε +ᵥ x)) := by
  classical
  -- `ρ g x`: the flow from `x` to `g +ᵥ x` contributed by the direction `g`; subtract the reverse
  let ρ : (Fin d → ℤ) → X → ℝ := fun g x => if g ∈ cube d 2 then φ g (g +ᵥ x) else 0
  have hρ : ∀ g, Measurable (ρ g) := fun g => by
    by_cases h : g ∈ cube d 2
    · simpa [ρ, h, Function.comp_def] using (hφ g).comp (hact g)
    · simp [ρ, h]
  have hb : ∀ g x, |ρ g x| ≤ c := fun g x => by
    by_cases h : g ∈ cube d 2
    · simpa [ρ, h] using hc g _
    · simpa [ρ, h] using (abs_nonneg _).trans (hc g x)
  have hsub : cube d 2 ⊆ steps d := fun g hg => by
    simp only [cube, steps, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc] at hg ⊢
    intro i; have := hg i; push_cast at this; omega
  have hneg : ∀ g, g ∈ steps d → -g ∈ steps d := fun g hg => by
    simp only [steps, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hg ⊢
    intro i; have := hg i; omega
  refine ⟨fun g x => ρ (-g) (g +ᵥ x) - ρ g x, fun g => ((hρ _).comp (hact g)).sub (hρ g),
    fun g x => ?_, fun g x => ?_, fun x => ?_⟩
  · simp
  · have h1 := abs_le.mp (hb (-g) (g +ᵥ x)); have h2 := abs_le.mp (hb g x)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have e1 : ∑ g ∈ steps d, ρ (-g) (g +ᵥ x) = ∑ ε ∈ cube d 2, φ ε x := by
      rw [Finset.sum_nbij' (t := steps d) (g := fun g => if g ∈ cube d 2 then φ g x else 0)
        (fun g => -g) (fun g => -g) hneg hneg (by simp) (by simp) (by intro g _; simp [ρ])]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    have e2 : ∑ g ∈ steps d, ρ g x = ∑ ε ∈ cube d 2, φ ε (ε +ᵥ x) := by
      simp only [ρ]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    rw [divergence, Finset.sum_sub_distrib, e1, e2, Finset.sum_sub_distrib]

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

/-- **Marks–Unger on the torus.** There are finitely many displacements, chosen measurably. -/
theorem torus_equidecomposition {k : ℕ} (hk : 1 ≤ k) {A B : Set (T k)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : (volume : Measure (T k)).real A = volume.real B)
    (hpos : 0 < (volume : Measure (T k)).real A) {a C₀ : ℝ} (ha : 0 < a)
    (bA : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      (volume : Measure (T k)).real (Metric.thickening δ (frontier A)) ≤ C₀ * δ ^ a)
    (bB : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      (volume : Measure (T k)).real (Metric.thickening δ (frontier B)) ≤ C₀ * δ ^ a) :
    ∃ (S : Finset (T k)) (τ : T k → T k), Measurable τ ∧ (∀ y ∈ A, τ y ∈ S) ∧
      BijOn (fun y => y + τ y) A B := by
  classical
  obtain ⟨s, hs⟩ := exists_nat_ge (2 / a)
  have hsa : 2 ≤ s * a := (div_le_iff₀ ha).mp hs
  let d := s * k + 6
  obtain ⟨u, h1, h2, h3⟩ := ((ae_discrepancy_le (k := k) (s := s) (d := d) le_rfl).and
    ((ae_exists_real_flow (k := k) (s := s) (d := d) le_rfl).and (ae_free (d := d) hk))).exists
  let _ := torusAction u
  have hv : ∀ (n : Fin d → ℤ) (y : T k), n +ᵥ y = y + shift n u := fun _ _ => rfl
  have hact : MeasurableAction d (T k) := fun g => by
    simp_rw [hv]; exact measurable_id.add_const _
  have hl : IsFree d (T k) := fun g x h => by
    by_contra hg; exact h3 g hg x h
  have hm : HasMarkers d (T k) := fun r =>
    exists_maximal_markers (fun g => shift g u) hv r
  have hd : 2 ≤ d := by omega
  obtain ⟨φ, c, m1, m2, m3⟩ := h2 A B hA hB hAB a C₀ hsa bA bB
  obtain ⟨θ, t1, t2, t3, t4⟩ := exists_antisymm_flow hact m1 m2
  obtain ⟨K⟩ := exists_cover hd hact hl hm 0
  obtain ⟨ψ, c', p1, p2, p3, p4⟩ := exists_borel_integral_flow hact hl K
    (f := fun x => A.indicator 1 x - B.indicator 1 x) t1 t3 t2 (fun x => by
      rw [t4]; simp only [hv]; rw [← m3 x]
      push_cast [Set.indicator_apply]; simp)
  obtain ⟨M, hM⟩ := h1 A hA a C₀ hsa bA
  set V := (volume : Measure (T k)).real A
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * |M| / V + 1)
  obtain ⟨L, γ, g1, g2, g3⟩ := exists_bijection_of_flow hact hl hm hA hB p1 p3 p2 p4
    (δ := V / 2) (by positivity) (N₀ := N₀) (fun N hN x => by
      have hN1 : (2 * |M| / V + 1) ≤ N := hN₀.trans (by exact_mod_cast hN)
      have h0 : 0 ≤ 2 * |M| / V := by positivity
      have hN1' : (1:ℝ) ≤ N := by linarith
      have e : {v ∈ (cube d N : Set (Fin d → ℤ)) | v +ᵥ x ∈ A}.ncard =
          ((cube d N).filter fun n => x + shift n u ∈ A).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hv]
      rw [e]
      have h := (abs_le.mp (hM N (by exact_mod_cast hN1') x)).1
      have hP : (0:ℝ) < (N:ℝ) ^ d := by positivity
      have hq : M * ((N:ℝ) ^ d / (N:ℝ) ^ 2) ≤ V / 2 * (N:ℝ) ^ d := by
        have h5 : 2 * |M| ≤ V * N := by
          have := (div_le_iff₀ hpos).mp (by linarith : 2 * |M| / V ≤ N); linarith
        have h6 : |M| / (N:ℝ) ^ 2 ≤ V / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hN1' (by positivity : 0 ≤ V * N)]
        calc M * ((N:ℝ) ^ d / (N:ℝ) ^ 2) ≤ |M| * ((N:ℝ) ^ d / (N:ℝ) ^ 2) := by
              gcongr; exact le_abs_self M
          _ = |M| / (N:ℝ) ^ 2 * (N:ℝ) ^ d := by ring
          _ ≤ _ := by gcongr
      linarith)
  refine ⟨(near_finite L).toFinset.image fun g => shift g u, fun y => shift (γ y) u, ?_, ?_, g3⟩
  · exact (Measurable.of_discrete (f := fun g : Fin d → ℤ => shift g u)).comp g1
  · intro y hy
    exact Finset.mem_image_of_mem _ (by simpa using g2 y hy)

/-! ## Dimension of convex boundaries -/

/-- Converse of `exists_volume_bound`: a bound `C δ^a` with `a > 0` gives dimension `< k`. -/
lemma upperMinkowskiDim_lt {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))} {a C : ℝ} (ha : 0 < a)
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, volume (Metric.thickening δ S) ≤ ENNReal.ofReal (C * δ ^ a)) :
    upperMinkowskiDim S < k := by
  have hlim : Tendsto (fun δ : ℝ => C * δ ^ (a / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => δ ^ (a / 2)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuous_rpow_const (by positivity : 0 ≤ a / 2)).tendsto 0
      rwa [Real.zero_rpow (by positivity)] at this
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul C
  have hle : upperMinkowskiDim S ≤ ((k - a / 2 : ℝ) : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds one_pos),
      nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with δ h1 h0 h2 h3
    have h0 : 0 < δ := h0
    have hl : Real.log δ < 0 := Real.log_neg h0 h3
    have hp : 0 < δ ^ (a / 2) := Real.rpow_pos_of_pos h0 _
    set V := volume (Metric.thickening δ S)
    have hV : V ≤ ENNReal.ofReal (δ ^ (a / 2)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have e : δ ^ a = δ ^ (a / 2) * δ ^ (a / 2) := by rw [← Real.rpow_add h0]; ring_nf
      rw [e, ← mul_assoc]; exact mul_le_of_le_one_left hp.le h2.le
    rcases eq_or_ne V 0 with hV0 | hV0
    · rw [hV0, ENNReal.log_zero, EReal.bot_div_of_neg_ne_bot (EReal.coe_neg'.mpr hl)
        (EReal.coe_ne_bot _)]
      simp
    have hT : V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
    have hVp : 0 < V.toReal := ENNReal.toReal_pos hV0 hT
    rw [ENNReal.log_pos_real hV0 hT]
    have h4 : Real.log V.toReal ≤ a / 2 * Real.log δ := by
      rw [← Real.log_rpow h0]
      exact Real.log_le_log hVp (ENNReal.toReal_le_of_le_ofReal hp.le hV)
    have h5 : a / 2 ≤ Real.log V.toReal / Real.log δ := (le_div_iff_of_neg hl).mpr h4
    have e : ((k : EReal) - ((Real.log V.toReal : ℝ) : EReal) / ((Real.log δ : ℝ) : EReal)) =
        (((k : ℝ) - Real.log V.toReal / Real.log δ : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.coe_div]; rfl
    rw [e]; exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine hle.trans_lt ?_
  have : ((k - a / 2 : ℝ) : EReal) < ((k : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  exact this

/-- The boundary of a bounded convex set with interior has dimension less than `k`. -/
lemma upperMinkowskiDim_convex {k : ℕ} {K : Set (EuclideanSpace ℝ (Fin k))} (hK : Convex ℝ K)
    (bK : Bornology.IsBounded K) (hi : (interior K).Nonempty) :
    upperMinkowskiDim (frontier K) < k := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  set v := volume (closure K)
  have hv : v ≠ ⊤ := bK.isCompact_closure.measure_lt_top.ne
  have hvi : volume (interior K) = v := by
    refine le_antisymm (measure_mono (interior_subset.trans subset_closure)) ?_
    have : closure K ⊆ interior K ∪ frontier K := fun x hx => by
      by_cases h : x ∈ interior K
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
    rw [hK.addHaar_frontier volume, add_zero]
  have inside : ∀ t : ℝ, 0 < t → t < 1 → Metric.thickening (t * ρ) (frontier K) ⊆
      AffineMap.homothety p (1 + t) '' closure K \ AffineMap.homothety p (1 - t) '' interior K := by
    intro t h0 h1 x hx
    obtain ⟨f, hf, hxf⟩ := Metric.mem_thickening_iff.mp hx
    have near : ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ < t * ρ → p + t⁻¹ • w ∈ interior K :=
      fun w hw => hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
          Real.norm_of_nonneg h0.le, inv_mul_lt_iff₀ h0]
        exact hw)
    rw [dist_eq_norm] at hxf
    constructor
    · refine ⟨(1 + t)⁻¹ • f + (t * (1 + t)⁻¹) • (p + t⁻¹ • (x - f)), ?_, ?_⟩
      · refine hK.closure hf.1 (interior_subset.trans subset_closure (near _ hxf))
          (by positivity) (by positivity) (by field_simp)
      · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
        have : (1 + t) ≠ 0 := by positivity
        match_scalars <;> field_simp <;> ring
    · rintro ⟨y, hy, rfl⟩
      apply hf.2
      have h2 := hK.interior hy (near (f - AffineMap.homothety p (1 - t) y)
        (by rw [norm_sub_rev]; exact hxf)) (by linarith : 0 ≤ 1 - t) h0.le (by ring)
      convert h2 using 1
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      match_scalars <;> field_simp <;> ring
  -- volume of the annulus: `((1+t)^k - (1-t)^k) v ≤ 2 k 2^k t v`
  have pow_sub_le : ∀ t : ℝ, 0 < t → t < 1 → (1 + t) ^ k - (1 - t) ^ k ≤ 2 * (k * 2 ^ k) * t := by
    intro t h0 h1
    have g : ∀ n : ℕ, (1 + t) ^ n - (1 - t) ^ n ≤ 2 * (n * 2 ^ n) * t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have a1 : (1 - t) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have a2 : (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        have a3 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have a4 : (1 + t) ^ (n+1) - (1 - t) ^ (n+1) =
            ((1 + t) ^ n - (1 - t) ^ n) + t * ((1 + t) ^ n + (1 - t) ^ n) := by ring
        have a5 : t * ((1 + t) ^ n + (1 - t) ^ n) ≤ t * (2 * 2 ^ n) := by gcongr; linarith
        have a6 : 0 ≤ (n:ℝ) * 2 ^ n * t := by positivity
        rw [a4]; push_cast; rw [pow_succ]; nlinarith
    exact g k
  refine upperMinkowskiDim_lt (a := 1) (C := 2 * (k * 2 ^ k) * v.toReal / ρ) one_pos ?_
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ρ := nhdsWithin_le_nhds (eventually_lt_nhds hρ)
  filter_upwards [self_mem_nhdsWithin, hev] with δ h0 h1
  have h0 : 0 < δ := h0
  have t0 : 0 < δ / ρ := by positivity
  have t1 : δ / ρ < 1 := (div_lt_one hρ).mpr h1
  have h2 := inside _ t0 t1
  rw [div_mul_cancel₀ _ hρ.ne'] at h2
  refine (measure_mono h2).trans ?_
  have hsub : AffineMap.homothety p (1 - δ / ρ) '' interior K ⊆
      AffineMap.homothety p (1 + δ / ρ) '' closure K := by
    rintro _ ⟨y, hy, rfl⟩
    set t := δ / ρ
    refine ⟨((1 - t) * (1 + t)⁻¹) • y + (2 * t * (1 + t)⁻¹) • p, ?_, ?_⟩
    · exact hK.closure (subset_closure (interior_subset hy)) (subset_closure (interior_subset hp))
        (mul_nonneg (by linarith) (by positivity)) (by positivity) (by field_simp; ring)
    · rw [AffineMap.homothety_apply, AffineMap.homothety_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      have : (1 + t) ≠ 0 := by positivity
      match_scalars <;> field_simp
      ring
  have hmi : MeasurableSet (AffineMap.homothety p (1 - δ / ρ) '' interior K) :=
    ((AffineMap.homothety_isOpenMap p _ (by linarith : (1 - δ / ρ) ≠ 0)) _
      isOpen_interior).measurableSet
  rw [measure_sdiff hsub hmi.nullMeasurableSet (by
    rw [Measure.addHaar_image_homothety]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hvi ▸ hv)),
    Measure.addHaar_image_homothety, Measure.addHaar_image_homothety, hvi]
  change _ * v - _ * v ≤ _
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (by positivity),
    abs_of_nonneg (pow_nonneg (by linarith) _), ← ENNReal.ofReal_toReal hv,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg (by linarith) _) ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.rpow_one, ← sub_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right (pow_sub_le _ t0 t1) ENNReal.toReal_nonneg).trans (le_of_eq ?_)
  ring

/-- The closed square of side `s` with lower left corner `c`. -/
def square (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ i, y i ∈ Icc (c i) (c i + s)}

end MarksUnger
