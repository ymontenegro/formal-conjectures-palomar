/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Steps

@[expose] public section

/-!
# Independent labels

One uniform variable on `I` encodes a countable family of independent uniform variables.
-/

open MeasureTheory Set Function unitInterval ProbabilityTheory
open scoped ENNReal symmDiff

namespace GaboriauLyons

/-- The distribution function of a probability without atoms on `I` is continuous. -/
lemma continuous_dist (ρ : Measure I) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] :
    Continuous fun x : I => ρ.real (Iic x) := by
  have hemb : MeasurableEmbedding (Subtype.val : I → ℝ) := .subtypeVal measurableSet_Icc
  let ρ' : Measure ℝ := ρ.map Subtype.val
  have : IsProbabilityMeasure ρ' := ⟨by rw [hemb.map_apply]; simp⟩
  have : NullSingletonClass ρ' := ⟨fun x => by
    rw [hemb.map_apply]
    exact (subsingleton_singleton.preimage Subtype.val_injective).measure_zero ρ⟩
  have hc : Continuous fun b : ℝ => ∫ _x in (0 : ℝ)..b, (1 : ℝ) ∂ρ' :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_const) 0
  refine (hc.comp continuous_subtypeVal).congr fun x => Eq.symm ?_
  simp only [comp_apply]
  rw [intervalIntegral.integral_of_le x.2.1, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def,
    measureReal_def, hemb.map_apply]
  congr 1
  have : Iic x = (Subtype.val ⁻¹' Ioc (0 : ℝ) x) ∪ {0} := by
    ext y
    simp only [mem_Iic, mem_union, mem_preimage, mem_Ioc, mem_singleton_iff]
    constructor
    · intro h
      rcases eq_or_ne y 0 with h0 | h0
      · exact Or.inr h0
      · exact Or.inl ⟨unitInterval.pos_iff_ne_zero.2 h0, h⟩
    · rintro (h | rfl)
      · exact h.2
      · exact unitInterval.nonneg'
  rw [this]
  exact le_antisymm ((measure_union_le _ _).trans (by simp)) (measure_mono subset_union_left)

/-- A probability without atoms on `I` is the image of the uniform one under an injective map. -/
lemma exists_quantile (ρ : Measure I) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] :
    ∃ Q : I → I, Measurable Q ∧ Injective Q ∧ (volume : Measure I).map Q = ρ := by
  let F : I → ℝ := fun x => ρ.real (Iic x)
  have hF : Continuous F := continuous_dist ρ
  have hmono : Monotone F := fun x y h => measureReal_mono (Iic_subset_Iic.2 h)
  have h1 : F 1 = 1 := by
    have : Iic (1 : I) = univ := eq_univ_of_forall fun x => unitInterval.le_one'
    simp [F, this]
  have h0 : F 0 = 0 := by
    have : Iic (0 : I) = {0} := by
      ext x; simp only [mem_Iic, mem_singleton_iff]
      exact ⟨fun h => le_antisymm h unitInterval.nonneg', fun h => h.le⟩
    simp [F, this, measureReal_def]
  let Q : I → I := fun t => sInf {x | (t : ℝ) ≤ F x}
  have hle : ∀ t x, Q t ≤ x ↔ (t : ℝ) ≤ F x := by
    intro t x
    have hcl : IsClosed {x | (t : ℝ) ≤ F x} := isClosed_le continuous_const hF
    have hmem : Q t ∈ {x | (t : ℝ) ≤ F x} :=
      hcl.sInf_mem ⟨1, by simpa [h1] using t.2.2⟩
    exact ⟨fun h => le_trans hmem (hmono h), fun h => sInf_le h⟩
  have hFQ : ∀ t, F (Q t) = t := by
    intro t
    obtain ⟨y, hy⟩ : (t : ℝ) ∈ range F := mem_range_of_exists_le_of_exists_ge hF
      ⟨0, h0.trans_le t.2.1⟩ ⟨1, h1.symm ▸ t.2.2⟩
    exact le_antisymm ((hmono ((hle t y).2 hy.ge)).trans hy.le) ((hle t _).1 le_rfl)
  have hQ : Measurable Q := by
    refine Monotone.measurable fun s t hst => ?_
    rw [hle, hFQ]; exact hst
  refine ⟨Q, hQ, fun s t h => Subtype.ext (by rw [← hFQ s, ← hFQ t, h]), ?_⟩
  have : IsProbabilityMeasure ((volume : Measure I).map Q) :=
    ⟨by rw [Measure.map_apply hQ .univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hQ measurableSet_Iic]
  have : Q ⁻¹' Iic x = Iic ⟨F x, measureReal_nonneg, measureReal_le_one⟩ := by
    ext t; exact hle t x
  rw [this, unitInterval.volume_Iic]
  exact ofReal_measureReal

theorem labels : LabelStatement := by
  intro ι _ hι
  obtain ⟨i₀⟩ := id hι
  let ν : Measure (ι → I) := Measure.infinitePi fun _ => volume
  have hev : ∀ i, MeasurePreserving (eval i) ν volume :=
    fun i => measurePreserving_eval_infinitePi (fun _ : ι => (volume : Measure I)) i
  have hν : NullSingletonClass ν := ⟨fun y => by
    refine measure_mono_null (t := eval i₀ ⁻¹' {y i₀}) (by rintro _ rfl; rfl) ?_
    rw [(hev i₀).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact measure_singleton _⟩
  let g : (ι → I) → I := sigmoid ∘ embeddingReal (ι → I)
  have hg : MeasurableEmbedding g := measurableEmbedding_sigmoid_comp_embeddingReal _
  let ρ := ν.map g
  have : IsProbabilityMeasure ρ := ⟨by rw [hg.map_apply]; simp⟩
  have : NullSingletonClass ρ := ⟨fun x => by
    rw [hg.map_apply]
    exact (subsingleton_singleton.preimage hg.injective).measure_zero ν⟩
  obtain ⟨Q, hQ, hQi, hQρ⟩ := exists_quantile ρ
  let φ : I → ι → I := fun t => hg.invFun (Q t)
  have hφ : Measurable φ := hg.measurable_invFun.comp hQ
  have hφν : (volume : Measure I).map φ = ν := by
    change volume.map (hg.invFun ∘ Q) = ν
    rw [← Measure.map_map hg.measurable_invFun hQ, hQρ,
      Measure.map_map hg.measurable_invFun hg.measurable, hg.leftInverse_invFun.comp_eq_id,
      Measure.map_id]
  let N : Set I := Q ⁻¹' range g
  have hN : MeasurableSet N := hQ hg.measurableSet_range
  have hN0 : volume Nᶜ = 0 := by
    change volume (Q ⁻¹' (range g)ᶜ) = 0
    rw [← Measure.map_apply hQ hg.measurableSet_range.compl, hQρ, hg.map_apply]
    simp
  have hinj : InjOn φ N := by
    rintro s ⟨a, ha⟩ t ⟨b, hb⟩ h
    refine hQi ?_
    have e : ∀ c, g (hg.invFun (g c)) = g c := fun c => by rw [hg.leftInverse_invFun]
    have := congrArg g h
    simp only [φ, ← ha, ← hb, e] at this
    rw [← ha, ← hb, this]
  have hℓ : ∀ i, (volume : Measure I).map (fun t => φ t i) = volume := fun i => by
    change volume.map (eval i ∘ φ) = volume
    rw [← Measure.map_map (measurable_pi_apply i) hφ, hφν, (hev i).map_eq]
  refine ⟨fun i t => φ t i, fun i => (measurable_pi_apply i).comp hφ, ?_, hℓ, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i t => φ t i)
      fun i => (measurable_pi_apply i).comp hφ]
    simp only [hℓ]
    exact hφν
  · intro s hs
    have hm : MeasurableSet (φ '' (s ∩ N)) := (hs.inter hN).image_of_measurable_injOn hφ
      (hinj.mono inter_subset_right)
    refine ⟨φ ⁻¹' (φ '' (s ∩ N)), ?_, ?_⟩
    · have : (⨆ i, MeasurableSpace.comap (fun t => φ t i) inferInstance) =
          MeasurableSpace.comap φ MeasurableSpace.pi := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl
      rw [this]
      exact ⟨_, hm, rfl⟩
    · refine measure_mono_null ?_ hN0
      rintro t (⟨h1, h2⟩ | ⟨⟨u, hu, he⟩, h2⟩) htN
      · exact h2 ⟨t, ⟨h1, htN⟩, rfl⟩
      · exact h2 (hinj hu.2 htN he ▸ hu.1)

end GaboriauLyons
