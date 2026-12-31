/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Piecewise translations

A map that moves every point by an element of `Γ` and is injective almost everywhere agrees almost
everywhere with a measure-preserving equivalence.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GaboriauLyons

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X}

theorem image_measure (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) {f : X → X}
    (hf : Measurable f) (ho : ∀ x, ∃ g : Γ, f x = g • x) {A : Set X} (hA : MeasurableSet A)
    (hinj : InjOn f A) : MeasurableSet (f '' A) ∧ μ (f '' A) = μ A := by
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  let P : ℕ → Set X := fun n => {x | f x = e n • x}
  have hP : ∀ n, MeasurableSet (P n) := fun n => measurableSet_eq_fun hf (hmp _).measurable
  let Q := disjointed P
  have hQ : ∀ n, MeasurableSet (Q n) := fun n => MeasurableSet.disjointed hP n
  have hQP : ∀ n, Q n ⊆ P n := disjointed_subset P
  have hU : ⋃ n, Q n = univ := by
    rw [iUnion_disjointed]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨g, hg⟩ := ho x
    obtain ⟨n, rfl⟩ := he g
    exact mem_iUnion.2 ⟨n, hg⟩
  have hAQ : A = ⋃ n, A ∩ Q n := by rw [← inter_iUnion, hU, inter_univ]
  have him : ∀ n, f '' (A ∩ Q n) = ((e n)⁻¹ • ·) ⁻¹' (A ∩ Q n) := by
    intro n
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : f x = e n • x := hQP n hx.2
      simpa [this] using hx
    · intro hy
      refine ⟨_, hy, ?_⟩
      have : f ((e n)⁻¹ • y) = e n • (e n)⁻¹ • y := hQP n hy.2
      simpa using this
  have hm : ∀ n, MeasurableSet (f '' (A ∩ Q n)) := fun n => by
    rw [him]; exact (hmp _).measurable (hA.inter (hQ n))
  have hfA : f '' A = ⋃ n, f '' (A ∩ Q n) := by rw [← image_iUnion, ← hAQ]
  have hdQ : Pairwise (Function.onFun Disjoint fun n => A ∩ Q n) := fun i j hij =>
    (disjoint_disjointed P hij).mono inter_subset_right inter_subset_right
  have hd : Pairwise (Function.onFun Disjoint fun n => f '' (A ∩ Q n)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := hinj hy.1 hx.1 hxy
    exact disjoint_left.1 (hdQ hij) hx hy
  refine ⟨hfA ▸ MeasurableSet.iUnion hm, ?_⟩
  rw [hfA, measure_iUnion hd hm]
  conv_rhs => rw [hAQ, measure_iUnion hdQ fun n => hA.inter (hQ n)]
  exact tsum_congr fun n => by
    rw [him]; exact (hmp _).measure_preimage (hA.inter (hQ n)).nullMeasurableSet

theorem exists_equiv [IsProbabilityMeasure μ]
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) {f : X → X}
    (hf : Measurable f) (ho : ∀ x, ∃ g : Γ, f x = g • x) {N : Set X} (hN : MeasurableSet N)
    (hN0 : μ Nᶜ = 0) (hinj : InjOn f N) :
    ∃ (T : X ≃ᵐ X) (G : Set X), MeasurePreserving T μ μ ∧ MeasurableSet G ∧ μ Gᶜ = 0 ∧
      (∀ (g : Γ) x, g • x ∈ G ↔ x ∈ G) ∧ G ⊆ N ∧ (∀ x ∈ G, T x = f x) ∧ ∀ x ∉ G, T x = x := by
  classical
  obtain ⟨hI, hIμ⟩ := image_measure hmp hf ho hN hinj
  have hI0 : μ (f '' N)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hI, hIμ]; exact (prob_compl_eq_zero_iff hN).1 hN0
  let G : Set X := ⋂ g : Γ, (g • ·) ⁻¹' (N ∩ f '' N)
  have hG : MeasurableSet G := MeasurableSet.iInter fun g => (hmp g).measurable (hN.inter hI)
  have hG0 : μ Gᶜ = 0 := by
    rw [compl_iInter]
    refine measure_iUnion_null fun g => ?_
    rw [← preimage_compl, (hmp g).measure_preimage (hN.inter hI).compl.nullMeasurableSet,
      compl_inter]
    exact measure_union_null hN0 hI0
  have hGi : ∀ (g : Γ) x, g • x ∈ G ↔ x ∈ G := by
    have h1 : ∀ (g : Γ) x, x ∈ G → g • x ∈ G := fun g x hx => mem_iInter.2 fun k => by
      have := mem_iInter.1 hx (k * g)
      simpa [mul_smul] using this
    exact fun g x => ⟨fun h => by simpa using h1 g⁻¹ _ h, h1 g x⟩
  have hGN : G ⊆ N := fun x hx => by have := (mem_iInter.1 hx 1).1; simpa using this
  have hGI : G ⊆ f '' N := fun x hx => by have := (mem_iInter.1 hx 1).2; simpa using this
  let F : X → X := fun x => if x ∈ G then f x else x
  have hF : Measurable F := Measurable.ite hG hf measurable_id
  have hFo : ∀ x, ∃ g : Γ, F x = g • x := fun x => by
    by_cases hx : x ∈ G
    · simpa [F, hx] using ho x
    · exact ⟨1, by simp [F, hx]⟩
  have hFG : ∀ x, F x ∈ G ↔ x ∈ G := fun x => by
    obtain ⟨g, hg⟩ := hFo x; rw [hg, hGi]
  have hFinj : Function.Injective F := by
    intro x y hxy
    have h : x ∈ G ↔ y ∈ G := by rw [← hFG x, hxy, hFG]
    by_cases hx : x ∈ G
    · have hy := h.1 hx
      simp only [F, hx, hy, ite_true] at hxy
      exact hinj (hGN hx) (hGN hy) hxy
    · have hy := mt h.2 hx
      simpa [F, hx, hy] using hxy
  have hFsurj : Function.Surjective F := by
    intro y
    by_cases hy : y ∈ G
    · obtain ⟨z, hz, rfl⟩ := hGI hy
      obtain ⟨g, hg⟩ := ho z
      have hzG : z ∈ G := by rw [hg, hGi] at hy; exact hy
      exact ⟨z, by simp [F, hzG]⟩
    · exact ⟨y, by simp [F, hy]⟩
  have hemb := hF.measurableEmbedding hFinj
  let T : X ≃ᵐ X :=
    { toEquiv := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
      measurable_toFun := hF
      measurable_invFun := fun s hs => by
        have : (Equiv.ofBijective F ⟨hFinj, hFsurj⟩).symm ⁻¹' s = F '' s :=
          ((Equiv.ofBijective F ⟨hFinj, hFsurj⟩).image_eq_preimage_symm s).symm
        exact this ▸ hemb.measurableSet_image.2 hs }
  refine ⟨T, G, ⟨hF, Measure.ext fun s hs => ?_⟩, hG, hG0, hGi, hGN, fun x hx => ?_, fun x hx => ?_⟩
  · change μ.map F s = μ s
    rw [Measure.map_apply hF hs]
    have := (image_measure hmp hF hFo (hF hs) hFinj.injOn).2
    rwa [image_preimage_eq _ hFsurj, eq_comm] at this
  · change F x = f x; simp [F, hx]
  · change F x = x; simp [F, hx]

end GaboriauLyons
