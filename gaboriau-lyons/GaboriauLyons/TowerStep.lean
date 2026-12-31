/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Steps
public import GaboriauLyons.Median
public import GaboriauLyons.PiecewiseEquiv

@[expose] public section

/-!
# One step of the tower

The base is halved at a median, and a stage of open edges joins the two halves.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GaboriauLyons

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

theorem exists_glue {S : ℕ → Set X} (hd : Pairwise (Function.onFun Disjoint S)) (θ : ℕ → Γ) :
    ∃ φ : X → X, (∀ j, ∀ x ∈ S j, φ x = θ j • x) ∧ ∀ x, x ∉ ⋃ j, S j → φ x = x := by
  classical
  refine ⟨fun x => if h : ∃ j, x ∈ S j then θ h.choose • x else x, fun j x hx => ?_, fun x hx => ?_⟩
  · have h : ∃ j, x ∈ S j := ⟨j, hx⟩
    have : h.choose = j := by
      by_contra hne
      exact disjoint_left.1 (hd hne) h.choose_spec hx
    simp only [h, dite_true, this]
  · have h : ¬ ∃ j, x ∈ S j := by simpa using hx
    simp only [h, dite_false]

theorem glue_measurable {𝒞 : MeasurableSpace X}
    (hinv : ∀ (g : Γ) s, MeasurableSet[𝒞] s → MeasurableSet[𝒞] ((g • ·) ⁻¹' s))
    {S : ℕ → Set X} (hS : ∀ j, MeasurableSet[𝒞] (S j)) {θ : ℕ → Γ} {φ : X → X}
    (h1 : ∀ j, ∀ x ∈ S j, φ x = θ j • x) (h2 : ∀ x, x ∉ ⋃ j, S j → φ x = x) :
    Measurable[𝒞, 𝒞] φ := by
  intro s hs
  have : φ ⁻¹' s = (⋃ j, S j ∩ (θ j • ·) ⁻¹' s) ∪ ((⋃ j, S j)ᶜ ∩ s) := by
    ext x
    by_cases hx : x ∈ ⋃ j, S j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      constructor
      · intro h
        refine Or.inl (mem_iUnion.2 ⟨j, hj, ?_⟩)
        rw [mem_preimage, h1 j x hj] at h
        exact h
      · rintro (h | h)
        · obtain ⟨i, hi, h⟩ := mem_iUnion.1 h
          rw [mem_preimage, h1 i x hi]; exact h
        · exact (h.1 hx).elim
    · rw [mem_preimage, h2 x hx]
      constructor
      · exact fun h => Or.inr ⟨hx, h⟩
      · rintro (h | h)
        · obtain ⟨i, hi, _⟩ := mem_iUnion.1 h
          exact (hx (mem_iUnion.2 ⟨i, hi⟩)).elim
        · exact h.2
  rw [this]
  exact (MeasurableSet.iUnion fun j => (hS j).inter (hinv _ _ hs)).union
    ((MeasurableSet.iUnion hS).compl.inter hs)

/-- The data of a step: `Y'` is the new base and `φ : Y' → Y \ Y'` is the matching. -/
structure IsTowerStep [m0 : MeasurableSpace X] (μ : Measure X) (ℬ' : MeasurableSpace X)
    (O : ℕ → Set X) (γ : ℕ → Γ) (Y : Set X) (h : X → ℝ) (φ ψ : X → X) (Y' : Set X) : Prop where
  mY' : MeasurableSet[ℬ'] Y'
  sub : Y' ⊆ Y
  mφ : ∀ 𝒞 : MeasurableSpace X, ℬ' ≤ 𝒞 →
    (∀ (g : Γ) s, MeasurableSet[𝒞] s → MeasurableSet[𝒞] ((g • ·) ⁻¹' s)) → Measurable[𝒞, 𝒞] φ
  mφ0 : Measurable[m0, m0] φ
  mψ0 : Measurable[m0, m0] ψ
  eφ : ∀ x, φ x = x ∨ ∃ j, x ∈ O j ∧ φ x = γ j • x
  eψ : ∀ x, ψ x = x ∨ ∃ j, ψ x ∈ O j ∧ x = γ j • ψ x
  maps : ∀ y ∈ Y', φ y ∈ Y \ Y'
  left : ∀ y ∈ Y', ψ (φ y) = y
  half : μ Y' = μ Y / 2
  defect : μ (Y \ (Y' ∪ φ '' Y')) = 0
  med : ∃ m, ∀ y ∈ Y', m ≤ h y ∧ h (φ y) ≤ m

theorem exists_towerStep {ℬ ℬ' : MeasurableSpace X} [m0 : MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ)
    (hle : ℬ ≤ m0) (hle' : ℬ' ≤ m0)
    (hinv : ∀ (g : Γ) s, MeasurableSet[ℬ'] s → MeasurableSet[ℬ'] ((g • ·) ⁻¹' s))
    {f : X → ℝ} (hf : Measurable[ℬ] f) (hf0 : ∀ c, μ (f ⁻¹' {c}) = 0)
    {O : ℕ → Set X} {γ : ℕ → Γ} (hst : @Stage Γ X _ _ m0 μ ℬ ℬ' O γ)
    {Y : Set X} (hY : MeasurableSet[ℬ] Y) (hY0 : μ Y ≠ 0) {h : X → ℝ} (hh : Measurable[ℬ] h) :
    ∃ (φ ψ : X → X) (Y' : Set X), @IsTowerStep Γ X _ _ m0 μ ℬ' O γ Y h φ ψ Y' := by
  obtain ⟨C, hCY, mC, hC1, hC2, m, hm1, hm2⟩ := exists_halves hle hf hf0 hY hY0 hh
  obtain ⟨S, mS, hSC, hSC', hd, hd', hz, hz'⟩ :=
    hst C (Y \ C) mC (hY.diff mC) (hC1.trans hC2.symm)
  set S' : ℕ → Set X := fun i => ((γ i)⁻¹ • ·) ⁻¹' S i
  have mS' : ∀ i, MeasurableSet[ℬ'] (S' i) := fun i => hinv _ _ (mS i)
  obtain ⟨φ, hφ1, hφ2⟩ := exists_glue hd γ
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_glue hd' fun i => (γ i)⁻¹
  have hφS : ∀ j, ∀ x ∈ S j, φ x ∈ S' j := fun j x hx => by
    rw [hφ1 j x hx]; simpa [S'] using hx
  have hsub : ⋃ i, S i ⊆ C := iUnion_subset fun i x hx => (hSC i hx).1
  have him : φ '' (⋃ i, S i) = ⋃ i, S' i := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨j, hφS j x hj⟩
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact ⟨_, mem_iUnion.2 ⟨j, hj⟩, by rw [hφ1 j _ hj]; simp⟩
  have hinv0 : ∀ (g : Γ) s, MeasurableSet[m0] s → MeasurableSet[m0] ((g • ·) ⁻¹' s) :=
    fun g s hs => (hmp g).measurable hs
  refine ⟨φ, ψ, ⋃ i, S i, ?_⟩
  refine
    { mY' := MeasurableSet.iUnion mS
      sub := hsub.trans hCY
      mφ := fun 𝒞 h𝒞 hi => glue_measurable hi (fun j => h𝒞 _ (mS j)) hφ1 hφ2
      mφ0 := glue_measurable hinv0 (fun j => hle' _ (mS j)) hφ1 hφ2
      mψ0 := glue_measurable hinv0 (fun j => hle' _ (mS' j)) hψ1 hψ2
      eφ := fun x => ?_
      eψ := fun x => ?_
      maps := fun y hy => ?_
      left := fun y hy => ?_
      half := ?_
      defect := ?_
      med := ⟨m, fun y hy => ⟨hm1 y (hsub hy), ?_⟩⟩ }
  · by_cases hx : x ∈ ⋃ j, S j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact Or.inr ⟨j, (hSC j hj).2, hφ1 j x hj⟩
    · exact Or.inl (hφ2 x hx)
  · by_cases hx : x ∈ ⋃ j, S' j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      refine Or.inr ⟨j, ?_, ?_⟩
      · rw [hψ1 j x hj]; exact (hSC j hj).2
      · rw [hψ1 j x hj]; simp
    · exact Or.inl (hψ2 x hx)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    have := hSC' j (hφS j y hj)
    exact ⟨this.1, fun h => this.2 (hsub h)⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [hψ1 j _ (hφS j y hj), hφ1 j y hj]; simp
  · rw [← hC1]
    refine le_antisymm (measure_mono hsub) ?_
    calc μ C ≤ μ ((C \ ⋃ i, S i) ∪ ⋃ i, S i) := measure_mono fun x hx => by
          by_cases h : x ∈ ⋃ i, S i
          exacts [Or.inr h, Or.inl ⟨hx, h⟩]
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hz, zero_add])
  · refine measure_mono_null (fun x hx => ?_) (measure_union_null hz hz')
    rw [him] at hx
    by_cases h : x ∈ C
    · exact Or.inl ⟨h, fun h' => hx.2 (Or.inl h')⟩
    · exact Or.inr ⟨⟨hx.1, h⟩, fun h' => hx.2 (Or.inr h')⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact hm2 _ (hSC' j (hφS j y hj))

/-- An integral over `Y` is the integral over `Y'` of the function plus its composition with `φ`. -/
theorem IsTowerStep.integral [Countable Γ] {ℬ' : MeasurableSpace X} [m0 : MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hle' : ℬ' ≤ m0) (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ)
    {O : ℕ → Set X} {γ : ℕ → Γ} {Y Y' : Set X} {h : X → ℝ} {φ ψ : X → X}
    (hp : @IsTowerStep Γ X _ _ m0 μ ℬ' O γ Y h φ ψ Y') {g : X → ℝ} (hg : Measurable g)
    (hgi : Integrable g μ) :
    ∫ y in Y', g y ∂μ + ∫ y in Y', g (φ y) ∂μ = ∫ y in Y, g y ∂μ := by
  have mY' : MeasurableSet Y' := hle' _ hp.mY'
  have ho : ∀ x, ∃ k : Γ, φ x = k • x := fun x => by
    rcases hp.eφ x with h | ⟨j, _, h⟩
    exacts [⟨1, by simpa using h⟩, ⟨_, h⟩]
  have hinj : InjOn φ Y' := fun x hx y hy hxy => by
    rw [← hp.left x hx, hxy, hp.left y hy]
  have mZ := (image_measure hmp hp.mφ0 ho mY' hinj).1
  have hmap : (μ.restrict Y').map φ = μ.restrict (φ '' Y') := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hp.mφ0 hs, Measure.restrict_apply (hp.mφ0 hs), Measure.restrict_apply hs,
      ← (image_measure hmp hp.mφ0 ho ((hp.mφ0 hs).inter mY') (hinj.mono inter_subset_right)).2]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, x, h2, rfl⟩
    · rintro ⟨h1, x, h2, rfl⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩
  have e1 : ∫ y in Y', g (φ y) ∂μ = ∫ y in φ '' Y', g y ∂μ := by
    rw [← hmap, integral_map hp.mφ0.aemeasurable hg.aestronglyMeasurable]
  have hdis : Disjoint Y' (φ '' Y') := disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := hx'
    exact (hp.maps y hy).2 hx
  rw [e1, ← setIntegral_union hdis mZ hgi.integrableOn hgi.integrableOn]
  refine setIntegral_congr_set ?_
  have hsub : Y' ∪ φ '' Y' ⊆ Y := union_subset hp.sub (by
    rintro _ ⟨y, hy, rfl⟩; exact (hp.maps y hy).1)
  exact ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], hp.defect⟩

end GaboriauLyons
