/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.PatternRounding

/-!
# The Borel integral flow

Lemma 5.4. First the deterministic step on an orbit: given a family of finite regions with separated
boundaries, `flowZ` rounds a flow on `ℤᵈ` to an integral one (`flowZ_spec`) and commutes with
translations (`flowZ_translate`). Then the Borel version.
-/

@[expose] public noncomputable section

open MeasureTheory
namespace MarksUnger

variable {d : ℕ}

/-! ### Translations -/

/-- The translate of a finite set. -/
def translate (g : Fin d → ℤ) (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  S.map (addRightEmbedding g)

lemma mem_translate {g v : Fin d → ℤ} {S : Finset (Fin d → ℤ)} : v ∈ translate g S ↔ v - g ∈ S := by
  simp only [translate, Finset.mem_map, addRightEmbedding_apply]
  exact ⟨fun ⟨a, ha, h⟩ => by rw [← h]; simpa using ha, fun h => ⟨_, h, by simp⟩⟩

lemma translate_translate (g h : Fin d → ℤ) (S : Finset (Fin d → ℤ)) : translate g (translate h S) =
    translate (g + h) S := by
  ext v; simp only [mem_translate, sub_sub]

lemma sum_translate {R : Type*} [AddCommMonoid R] (g : Fin d → ℤ) (S : Finset (Fin d → ℤ))
    (F : (Fin d → ℤ) → R) : ∑ v ∈ translate g S, F v = ∑ v ∈ S, F (v + g) := by
  simp [translate, Finset.sum_map]

/-- The translate of a flow. -/
def translateFlow (g : Fin d → ℤ) (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → (Fin d → ℤ) →
    ℝ :=
  fun u v => φ (u + g) (v + g)

lemma IsFlow.translate {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (h : IsFlow φ) (g : Fin d → ℤ) :
    IsFlow (translateFlow g φ) where
  anti u v := h.anti _ _
  support u v h0 := by simpa using h.support _ _ h0
  integral u := by
    obtain ⟨m, hm⟩ := h.integral (u + g)
    exact ⟨m, by rw [← hm]; simp only [translateFlow, add_right_comm]⟩

/-- The lower corner of the box containing `S`. -/
def corner₀ (S : Finset (Fin d → ℤ)) : Fin d → ℤ :=
  if h : S.Nonempty then fun i => S.inf' h fun v => v i else 0

lemma corner₀_translate (g : Fin d → ℤ) {S : Finset (Fin d → ℤ)} (h : S.Nonempty) :
    corner₀ (translate g S) = corner₀ S + g := by
  have h' : (translate g S).Nonempty := by simpa [translate] using h
  funext i
  simp only [corner₀, h, h', dite_true, Pi.add_apply]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv, e⟩ := S.exists_mem_eq_inf' h fun v => v i
    rw [e]
    exact Finset.inf'_le (fun v => v i) (mem_translate.mpr (by simpa using hv) : v + g ∈ translate g
        S)
  · refine Finset.le_inf' _ _ fun v hv => ?_
    have := Finset.inf'_le (fun v => v i) (mem_translate.mp hv)
    simp only [Pi.sub_apply] at this
    linarith

/-- The normal form: the corner is at 0. -/
def normalize (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := translate (-corner₀ S) S

lemma normalize_translate (g : Fin d → ℤ) {S : Finset (Fin d → ℤ)} (h : S.Nonempty) :
    normalize (translate g S) = normalize S := by
  rw [normalize, corner₀_translate g h, translate_translate, normalize]; congr 1; abel

lemma preconnected_translate {A B : Set (Fin d → ℤ)} (g : Fin d → ℤ) (h : ∀ v, v ∈ B ↔ v - g ∈ A)
    (hA : ((latticeGraph d).induce A).Preconnected) : ((latticeGraph d).induce B).Preconnected := by
  let f : (latticeGraph d).induce A →g (latticeGraph d).induce B :=
    { toFun := fun v => ⟨v.1 + g, (h _).mpr (by simp)⟩
      map_rel' := fun {a b} hab => by
        have hab : (latticeGraph d).Adj a.1 b.1 := hab
        change (latticeGraph d).Adj (a.1 + g) (b.1 + g)
        exact ⟨fun e => hab.1 (add_right_cancel e), by simpa using hab.2⟩ }
  intro x y
  have := (hA ⟨x.1 - g, (h _).mp x.2⟩ ⟨y.1 - g, (h _).mp y.2⟩).map f
  have e : ∀ z : B, f ⟨z.1 - g, (h _).mp z.2⟩ = z := fun z => Subtype.ext (by simp [f])
  rwa [e, e] at this

lemma Admissible.translate {S : Finset (Fin d → ℤ)} (h : Admissible S) (g : Fin d → ℤ) : Admissible
    (translate g S) :=
  ⟨preconnected_translate g (fun v => by simp [mem_translate]) h.1,
    preconnected_translate g (fun v => by simp [mem_translate]) h.2⟩

/-! ### The two choices, translated -/

/-- The correction chosen for a pattern. -/
def corrChoice (S : Finset (Fin d → ℤ)) := (exists_correction S).choose

/-- The interior values chosen for a pattern. -/
def intChoice (K : Finset (Fin d → ℤ)) := (exists_inner_rounding K).choose

/-- The correction on the boundary of `S`, chosen in normal form. -/
def corr (S : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u v w : Fin d → ℤ) : ℝ :=
  corrChoice (normalize S) (translateFlow (corner₀ S) φ) (u - corner₀ S) (v - corner₀ S)
      (w - corner₀ S)

/-- The integer values inside `K`, chosen in normal form. -/
def inner (K : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u v : Fin d → ℤ) : ℤ :=
  intChoice (normalize K) (translateFlow (corner₀ K) φ) (u - corner₀ K) (v - corner₀ K)

lemma measurable_translateFlow (g : Fin d → ℤ) : Measurable (translateFlow g) :=
  measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v =>
    (measurable_pi_apply (v + g)).comp (measurable_pi_apply (u + g))

lemma measurable_corr (S : Finset (Fin d → ℤ)) (u v w : Fin d → ℤ) : Measurable fun φ =>
    corr S φ u v w :=
  ((exists_correction (normalize S)).choose_spec.1 _ _ _).comp (measurable_translateFlow _)

lemma measurable_inner (K : Finset (Fin d → ℤ)) (u v : Fin d → ℤ) : Measurable fun φ =>
    inner K φ u v :=
  ((exists_inner_rounding (normalize K)).choose_spec.1 _ _).comp (measurable_translateFlow _)

lemma mem_normalize {S : Finset (Fin d → ℤ)} {v : Fin d → ℤ} : v - corner₀ S ∈ normalize S ↔
    v ∈ S := by
  simp [normalize, mem_translate]

lemma adj_translate {u v : Fin d → ℤ} (g : Fin d → ℤ) :
    (latticeGraph d).Adj (u - g) (v - g) ↔ (latticeGraph d).Adj u v := by
  simp only [adj_iff, sub_sub_sub_cancel_right, ne_eq, sub_left_inj]

lemma corr_anti1 (S : Finset (Fin d → ℤ)) (φ u v w) : corr S φ u v w = -corr S φ v u w :=
  (exists_correction (normalize S)).choose_spec.2.1 _ _ _ _

lemma corr_anti2 (S : Finset (Fin d → ℤ)) (φ u v w) : corr S φ u v w = -corr S φ u w v :=
  (exists_correction (normalize S)).choose_spec.2.2.1 _ _ _ _

lemma corr_support (S : Finset (Fin d → ℤ)) (φ u v w) (h : corr S φ u v w ≠ 0) :
    (latticeGraph d).Adj u v ∧ (latticeGraph d).Adj u w ∧ (latticeGraph d).Adj v w ∧ Cuts S u v w :=
        by
  have := (exists_correction (normalize S)).choose_spec.2.2.2.1 _ _ _ _ h
  simpa only [adj_translate, Cuts, mem_normalize] using this

lemma corr_bound (S : Finset (Fin d → ℤ)) (φ u v w) : |corr S φ u v w| ≤ 6 :=
  (exists_correction (normalize S)).choose_spec.2.2.2.2.1 _ _ _ _

lemma corr_integral {S : Finset (Fin d → ℤ)} (hS : Admissible S) {φ} (hφ : IsFlow φ) {u v : Fin d →
    ℤ}
    (huv : (latticeGraph d).Adj u v) (hs : ¬ (u ∈ S ↔ v ∈ S)) :
    ∃ m : ℤ, φ u v + ∑ g ∈ steps d, corr S φ u v (u + g) = m := by
  obtain ⟨m, hm⟩ := (exists_correction (normalize S)).choose_spec.2.2.2.2.2 (hS.translate _) _
      (hφ.translate (corner₀ S))
    (u - corner₀ S) (v - corner₀ S) ((adj_translate _).mpr huv)
        (by simpa only [mem_normalize] using hs)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [translateFlow, sub_add_cancel, corr, add_sub_right_comm]
  rfl

lemma corr_translate (g : Fin d → ℤ) {S : Finset (Fin d → ℤ)} (h : S.Nonempty) (φ u v w) :
    corr (translate g S) φ (u + g) (v + g) (w + g) = corr S (translateFlow g φ) u v w := by
  have e : translateFlow (corner₀ S + g) φ = translateFlow (corner₀ S) (translateFlow g φ) := by
    funext u v; simp only [translateFlow, add_assoc]
  simp only [corr, normalize_translate g h, corner₀_translate g h, e, add_sub_add_right_eq_sub]

lemma inner_translate (g : Fin d → ℤ) {S : Finset (Fin d → ℤ)} (h : S.Nonempty) (φ u v) :
    inner (translate g S) φ (u + g) (v + g) = inner S (translateFlow g φ) u v := by
  have e : translateFlow (corner₀ S + g) φ = translateFlow (corner₀ S) (translateFlow g φ) := by
    funext u v; simp only [translateFlow, add_assoc]
  simp only [inner, normalize_translate g h, corner₀_translate g h, e, add_sub_add_right_eq_sub]

lemma inner_spec (K : Finset (Fin d → ℤ)) {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (ha : ∀ u v, φ u v = -φ v u) (hd : ∀ u ∈ K, ∃ m : ℤ, ∑ v ∈ K, φ u v = (m : ℝ)) :
    (∀ u ∈ K, ∀ v ∈ K, inner K φ u v = -inner K φ v u) ∧
      (∀ u ∈ K, ∀ v ∈ K, ⌊φ u v⌋ ≤ inner K φ u v ∧ inner K φ u v ≤ ⌈φ u v⌉) ∧
      ∀ u ∈ K, ∑ v ∈ K, (inner K φ u v : ℝ) = ∑ v ∈ K, φ u v := by
  have hs : ∀ F : (Fin d → ℤ) → ℝ, ∑ v ∈ normalize K, F v = ∑ v ∈ K, F (v - corner₀ K) := fun F =>
      by
    rw [normalize, sum_translate]; simp only [← sub_eq_add_neg]
  obtain ⟨a, b, c⟩ := (exists_inner_rounding (normalize K)).choose_spec.2 (translateFlow (corner₀ K)
      φ) (fun u v => ha _ _)
    (fun u hu => by
      obtain ⟨m, hm⟩ := hd (u + corner₀ K) (mem_normalize.mp (by simpa using hu))
      exact ⟨m, by rw [hs, ← hm]; simp only [translateFlow, sub_add_cancel]⟩)
  refine ⟨fun u hu v hv => a _ (mem_normalize.mpr hu) _ (mem_normalize.mpr hv), fun u hu v hv => ?_,
    fun u hu => ?_⟩
  · have := b _ (mem_normalize.mpr hu) _ (mem_normalize.mpr hv)
    change _ ≤ inner K φ u v ∧ inner K φ u v ≤ _ at this
    simpa only [translateFlow, sub_add_cancel] using this
  · have := c _ (mem_normalize.mpr hu)
    rw [hs, hs] at this
    simp only [translateFlow, sub_add_cancel] at this
    exact this

/-! ### The deterministic step on an orbit -/

/-- A family of admissible regions covering `ℤᵈ` whose boundaries share no vertices. -/
structure Good (𝓕 : Set (Finset (Fin d → ℤ))) : Prop where
  admissible : ∀ S ∈ 𝓕, Admissible S
  separated : ∀ S ∈ 𝓕, ∀ S' ∈ 𝓕, ∀ u v w, (latticeGraph d).Adj u v → (latticeGraph d).Adj u w →
    ¬ (u ∈ S ↔ v ∈ S) → ¬ (u ∈ S' ↔ w ∈ S') → S = S'
  covers : ∀ u, ∃ S ∈ 𝓕, u ∈ S

open Classical in
/-- The total correction on a triangle: that of the unique region cutting it. -/
def total (𝓕 : Set (Finset (Fin d → ℤ))) (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u v w : Fin d → ℤ) : ℝ :=
  if h : ∃ S ∈ 𝓕, Cuts S u v w then corr h.choose φ u v w else 0

lemma total_eq {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕) {S} (hS : S ∈ 𝓕) {u v w : Fin d → ℤ}
    (hc : Cuts S u v w) (φ) : total 𝓕 φ u v w = corr S φ u v w := by
  have h : ∃ S ∈ 𝓕, Cuts S u v w := ⟨S, hS, hc⟩
  rw [total, dite_eq_left h]
  by_cases ha : (latticeGraph d).Adj u v ∧ (latticeGraph d).Adj u w
  · have : h.choose = S := by
      rcases h.choose_spec.2 with h1 | h1 <;> rcases hc with h2 | h2
      · exact h𝓕.separated _ h.choose_spec.1 _ hS _ _ _ ha.1 ha.1 h1 h2
      · exact h𝓕.separated _ h.choose_spec.1 _ hS _ _ _ ha.1 ha.2 h1 h2
      · exact h𝓕.separated _ h.choose_spec.1 _ hS _ _ _ ha.2 ha.1 h1 h2
      · exact h𝓕.separated _ h.choose_spec.1 _ hS _ _ _ ha.2 ha.2 h1 h2
    rw [this]
  · have : ∀ S, corr S φ u v w = 0 := fun S => by
      by_contra h
      exact ha ⟨(corr_support S φ u v w h).1, (corr_support S φ u v w h).2.1⟩
    rw [this, this]

lemma total_zero {𝓕 : Set (Finset (Fin d → ℤ))} {u v w : Fin d → ℤ}
    (h : ¬ ∃ S ∈ 𝓕, Cuts S u v w) (φ) : total 𝓕 φ u v w = 0 := dite_eq_right h

lemma total_support {𝓕 : Set (Finset (Fin d → ℤ))} {φ} {u v w : Fin d → ℤ} (h : total 𝓕 φ u v w ≠ 0)
    :
    (latticeGraph d).Adj u v ∧ (latticeGraph d).Adj u w ∧ (latticeGraph d).Adj v w := by
  by_cases h' : ∃ S ∈ 𝓕, Cuts S u v w
  · rw [total, dite_eq_left h'] at h
    have := corr_support _ _ _ _ _ h
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · exact absurd (total_zero h' φ) h

lemma total_bound (𝓕 : Set (Finset (Fin d → ℤ))) (φ) (u v w : Fin d → ℤ) : |total 𝓕 φ u v w| ≤ 6 :=
    by
  by_cases h : ∃ S ∈ 𝓕, Cuts S u v w
  · rw [total, dite_eq_left h]; exact corr_bound _ _ _ _ _
  · rw [total_zero h]; simp

lemma total_anti1 {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕) (φ) (u v w : Fin d → ℤ) :
    total 𝓕 φ u v w = -total 𝓕 φ v u w := by
  have e : ∀ S : Finset (Fin d → ℤ), Cuts S u v w ↔ Cuts S v u w := fun S => by
    unfold Cuts; tauto
  by_cases h : ∃ S ∈ 𝓕, Cuts S u v w
  · obtain ⟨S, hS, hc⟩ := h
    rw [total_eq h𝓕 hS hc, total_eq h𝓕 hS ((e S).mp hc), corr_anti1]
  · rw [total_zero h, total_zero (by simpa only [e] using h), neg_zero]

lemma total_anti2 {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕) (φ) (u v w : Fin d → ℤ) :
    total 𝓕 φ u v w = -total 𝓕 φ u w v := by
  have e : ∀ S : Finset (Fin d → ℤ), Cuts S u v w ↔ Cuts S u w v := fun S => by
    unfold Cuts; tauto
  by_cases h : ∃ S ∈ 𝓕, Cuts S u v w
  · obtain ⟨S, hS, hc⟩ := h
    rw [total_eq h𝓕 hS hc, total_eq h𝓕 hS ((e S).mp hc), corr_anti2]
  · rw [total_zero h, total_zero (by simpa only [e] using h), neg_zero]

/-- The flow corrected on the boundaries. -/
def corrected (𝓕 : Set (Finset (Fin d → ℤ))) (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u v : Fin d → ℤ) : ℝ := φ u v + ∑ g ∈ steps d, total 𝓕 φ u v (u + g)

section Corrected
variable {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕) {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
  (hφ : IsFlow φ)
include h𝓕

include hφ in
lemma corrected_anti (u v : Fin d → ℤ) : corrected 𝓕 φ u v = -corrected 𝓕 φ v u := by
  classical
  unfold corrected
  rw [sum_steps (F := fun w => total 𝓕 φ u v w) (W := nbhd u ∪ nbhd v) Finset.subset_union_left
      fun w _ h => (total_support h).2.1.2,
    sum_steps (F := fun w => total 𝓕 φ v u w) (W := nbhd u ∪ nbhd v) Finset.subset_union_right
      fun w _ h => (total_support h).2.1.2, hφ.anti u v,
    Finset.sum_congr rfl fun w _ => total_anti1 h𝓕 φ u v w, Finset.sum_neg_distrib]
  ring

omit h𝓕 in
include hφ in
lemma corrected_support (u v : Fin d → ℤ) (h : corrected 𝓕 φ u v ≠ 0) : IsStep (v - u) := by
  by_contra hn
  refine h ?_
  have h1 : φ u v = 0 := by by_contra h; exact hn (hφ.support _ _ h)
  have h2 : ∀ w, total 𝓕 φ u v w = 0 := fun w => by by_contra h; exact hn (total_support h).1.2
  simp [corrected, h1, h2]

lemma corrected_div (u : Fin d → ℤ) :
    ∑ g ∈ steps d, corrected 𝓕 φ u (u + g) = ∑ g ∈ steps d, φ u (u + g) := by
  have : ∑ g ∈ steps d, ∑ h ∈ steps d, total 𝓕 φ u (u + g) (u + h) =
      -∑ g ∈ steps d, ∑ h ∈ steps d, total 𝓕 φ u (u + g) (u + h) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun h _ => total_anti2 h𝓕 φ _ _ _
  simp only [corrected, Finset.sum_add_distrib]
  linarith

include hφ in
lemma corrected_integral {S} (hS : S ∈ 𝓕) {u v : Fin d → ℤ} (huv : (latticeGraph d).Adj u v)
    (hs : ¬ (u ∈ S ↔ v ∈ S)) : ∃ m : ℤ, corrected 𝓕 φ u v = m := by
  obtain ⟨m, hm⟩ := corr_integral (h𝓕.admissible S hS) hφ huv hs
  refine ⟨m, ?_⟩
  rw [← hm, corrected]
  congr 1
  exact Finset.sum_congr rfl fun g _ => total_eq h𝓕 hS (Or.inl hs) φ

omit h𝓕 in
lemma corrected_bound (u v : Fin d → ℤ) : |corrected 𝓕 φ u v - φ u v| ≤ 6 * (steps d).card := by
  rw [corrected, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ =>
    total_bound 𝓕 φ u v (u + g)).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Corrected

/-- The vertices lying in the same regions as `u`. -/
def atom (𝓕 : Set (Finset (Fin d → ℤ))) (u : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {v | ∀ S ∈ 𝓕, (u ∈ S ↔ v ∈ S)}

open Classical in
/-- The atom of `u`, as a finite set. -/
def atomSet (𝓕 : Set (Finset (Fin d → ℤ))) (u : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  if h : (atom 𝓕 u).Finite then h.toFinset else ∅

lemma mem_atomSet {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕) {u v : Fin d → ℤ} :
    v ∈ atomSet 𝓕 u ↔ ∀ S ∈ 𝓕, (u ∈ S ↔ v ∈ S) := by
  have : (atom 𝓕 u).Finite := by
    obtain ⟨S, hS, hu⟩ := h𝓕.covers u
    exact S.finite_toSet.subset fun v hv => (hv S hS).mp hu
  rw [atomSet, dite_eq_left this, Set.Finite.mem_toFinset]; rfl

lemma atomSet_eq {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕) {u v : Fin d → ℤ}
    (h : v ∈ atomSet 𝓕 u) : atomSet 𝓕 v = atomSet 𝓕 u := by
  ext w
  rw [mem_atomSet h𝓕] at h ⊢
  rw [mem_atomSet h𝓕]
  exact forall₂_congr fun S hS => by rw [h S hS]

lemma atomSet_self {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕) (u : Fin d → ℤ) : u ∈ atomSet 𝓕 u :=
  (mem_atomSet h𝓕).mpr fun _ _ => Iff.rfl

open Classical in
/-- **The integral flow on an orbit.** -/
def flowZ (𝓕 : Set (Finset (Fin d → ℤ))) (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u v : Fin d → ℤ) : ℤ :=
  if v ∈ atomSet 𝓕 u then inner (atomSet 𝓕 u) (corrected 𝓕 φ) u v else ⌊corrected 𝓕 φ u v⌋

/-- **The deterministic step of Lemma 5.4.** -/
theorem flowZ_spec {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕)
    {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hφ : IsFlow φ) :
    (∀ u v, flowZ 𝓕 φ u v = -flowZ 𝓕 φ v u) ∧
      (∀ u v, |(flowZ 𝓕 φ u v : ℝ) - φ u v| ≤ 6 * (steps d).card + 1) ∧
      (∀ u v, ¬ IsStep (v - u) → flowZ 𝓕 φ u v = 0) ∧
      ∀ u, ∑ g ∈ steps d, (flowZ 𝓕 φ u (u + g) : ℝ) = ∑ g ∈ steps d, φ u (u + g) := by
  classical
  have fa := corrected_anti h𝓕 hφ
  have fs := corrected_support (𝓕 := 𝓕) hφ
  -- outside the atom the corrected flow is already integral
  have outside : ∀ u v, v ∉ atomSet 𝓕 u → ∃ m : ℤ, corrected 𝓕 φ u v = m := by
    intro u v hv
    by_cases hp : IsStep (v - u)
    · rw [mem_atomSet h𝓕] at hv
      push Not at hv
      obtain ⟨S, hS, hs⟩ := hv
      have hs' : ¬ (u ∈ S ↔ v ∈ S) := by tauto
      exact corrected_integral h𝓕 hφ hS ⟨fun e => hs' (e ▸ Iff.rfl), hp⟩ hs'
    · exact ⟨0, by by_contra h; exact hp (fs u v (by simpa using h))⟩
  have outside' : ∀ u v, v ∉ atomSet 𝓕 u → (flowZ 𝓕 φ u v : ℝ) = corrected 𝓕 φ u v := by
    intro u v hv
    obtain ⟨m, hm⟩ := outside u v hv
    rw [flowZ, ite_eq_right hv, hm, Int.floor_intCast]
  have sumW : ∀ u, ∑ v ∈ nbhd u ∪ atomSet 𝓕 u, corrected 𝓕 φ u v = ∑ g ∈ steps d, φ u (u + g) :=
    fun u => by
    rw [← corrected_div h𝓕 u, sum_steps (F := fun v => corrected 𝓕 φ u v) Finset.subset_union_left
      fun v _ h => fs u v h]
  have part : ∀ (u : Fin d → ℤ) (F : (Fin d → ℤ) → ℝ), ∑ v ∈ nbhd u ∪ atomSet 𝓕 u, F v =
      ∑ v ∈ (nbhd u ∪ atomSet 𝓕 u) \ atomSet 𝓕 u, F v + ∑ v ∈ atomSet 𝓕 u, F v := fun u F =>
    (Finset.sum_sdiff Finset.subset_union_right).symm
  have inside : ∀ u, ∃ m : ℤ, ∑ v ∈ atomSet 𝓕 u, corrected 𝓕 φ u v = (m : ℝ) := by
    intro u
    obtain ⟨m, hm⟩ := hφ.integral u
    choose! k hk using outside u
    refine ⟨m - ∑ v ∈ (nbhd u ∪ atomSet 𝓕 u) \ atomSet 𝓕 u, k v, ?_⟩
    have h1 := sumW u
    rw [hm, part, Finset.sum_congr rfl fun v hv => hk v (Finset.mem_sdiff.mp hv).2] at h1
    push_cast; linarith
  have ok : ∀ u, _ := fun u => inner_spec (atomSet 𝓕 u) fa fun v hv => by
    rw [← atomSet_eq h𝓕 hv]; exact inside v
  have bounds : ∀ u v, ⌊corrected 𝓕 φ u v⌋ ≤ flowZ 𝓕 φ u v ∧ flowZ 𝓕 φ u v ≤ ⌈corrected 𝓕 φ u v⌉ :=
      by
    intro u v
    by_cases hv : v ∈ atomSet 𝓕 u
    · rw [flowZ, ite_eq_left hv]; exact (ok u).2.1 u (atomSet_self h𝓕 u) v hv
    · rw [flowZ, ite_eq_right hv]; exact ⟨le_rfl, Int.floor_le_ceil _⟩
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v hp => ?_, fun u => ?_⟩
  · by_cases hv : v ∈ atomSet 𝓕 u
    · have e := atomSet_eq h𝓕 hv
      have hu : u ∈ atomSet 𝓕 v := by rw [e]; exact atomSet_self h𝓕 u
      rw [flowZ, ite_eq_left hv, flowZ, ite_eq_left hu, e]
      exact (ok u).1 u (atomSet_self h𝓕 u) v hv
    · have hu : u ∉ atomSet 𝓕 v := fun h => hv (by rw [atomSet_eq h𝓕 h]; exact atomSet_self h𝓕 v)
      have := fa u v
      rw [← outside' u v hv, ← outside' v u hu] at this
      exact_mod_cast this
  · have h1 := abs_le.mp (corrected_bound (𝓕 := 𝓕) (φ := φ) u v)
    have h2 : (⌊corrected 𝓕 φ u v⌋ : ℝ) ≤ flowZ 𝓕 φ u v := by exact_mod_cast (bounds u v).1
    have h3 : (flowZ 𝓕 φ u v : ℝ) ≤ ⌈corrected 𝓕 φ u v⌉ := by exact_mod_cast (bounds u v).2
    have h4 := Int.lt_floor_add_one (corrected 𝓕 φ u v)
    have h5 := Int.ceil_lt_add_one (corrected 𝓕 φ u v)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · have h0 : corrected 𝓕 φ u v = 0 := by by_contra h; exact hp (fs u v h)
    have := bounds u v
    rw [h0] at this
    simp only [Int.floor_zero, Int.ceil_zero] at this
    exact le_antisymm this.2 this.1
  · have hz : ∀ v, (flowZ 𝓕 φ u v : ℝ) ≠ 0 → IsStep (v - u) := fun v h => by
      by_contra hp
      have h0 : corrected 𝓕 φ u v = 0 := by by_contra h; exact hp (fs u v h)
      have := bounds u v
      rw [h0] at this
      simp only [Int.floor_zero, Int.ceil_zero] at this
      exact h (by rw [le_antisymm this.2 this.1]; simp)
    rw [sum_steps (F := fun v => (flowZ 𝓕 φ u v : ℝ)) (W := nbhd u ∪ atomSet 𝓕 u)
      Finset.subset_union_left fun v _ h => hz v h, ← sumW u, part, part]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => outside' u v (Finset.mem_sdiff.mp hv).2
    · rw [← (ok u).2.2 u (atomSet_self h𝓕 u)]
      exact Finset.sum_congr rfl fun v hv => by rw [flowZ, ite_eq_left hv]

/-! ### Equivariance -/

/-- The family seen from the origin `g`. -/
def translateFam (g : Fin d → ℤ) (𝓕 : Set (Finset (Fin d → ℤ))) : Set (Finset (Fin d → ℤ)) :=
  {S | translate g S ∈ 𝓕}

lemma translate_mem {g u : Fin d → ℤ} {S : Finset (Fin d → ℤ)} : u + g ∈ translate g S ↔ u ∈ S := by
  simp [mem_translate]

lemma exists_translate (g : Fin d → ℤ) (S : Finset (Fin d → ℤ)) : ∃ S', translate g S' = S :=
  ⟨translate (-g) S, by ext v; simp [mem_translate]⟩

lemma total_translate (g : Fin d → ℤ) {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕)
    (h𝓕' : Good (translateFam g 𝓕)) (φ) (u v w : Fin d → ℤ) :
    total (translateFam g 𝓕) (translateFlow g φ) u v w = total 𝓕 φ (u + g) (v + g) (w + g) := by
  have e : ∀ S, Cuts (translate g S) (u + g) (v + g) (w + g) ↔ Cuts S u v w := fun S => by
    simp only [Cuts, translate_mem]
  by_cases h : ∃ S ∈ translateFam g 𝓕, Cuts S u v w
  · obtain ⟨S, hS, hc⟩ := h
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h; simp [Cuts] at hc
    rw [total_eq h𝓕' hS hc, total_eq h𝓕 hS ((e S).mpr hc), corr_translate g hne]
  · rw [total_zero h, total_zero]
    rintro ⟨S, hS, hc⟩
    obtain ⟨S, rfl⟩ := exists_translate g S
    exact h ⟨S, hS, (e S).mp hc⟩

lemma corrected_translate (g : Fin d → ℤ) {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕)
    (h𝓕' : Good (translateFam g 𝓕)) (φ) :
    corrected (translateFam g 𝓕) (translateFlow g φ) = translateFlow g (corrected 𝓕 φ) := by
  funext u v
  simp only [corrected, translateFlow]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [add_right_comm u g h]
  exact total_translate g h𝓕 h𝓕' φ _ _ _

/-- `flowZ` commutes with translations. -/
theorem flowZ_translate (g : Fin d → ℤ) {𝓕 : Set (Finset (Fin d → ℤ))} (h𝓕 : Good 𝓕)
    (h𝓕' : Good (translateFam g 𝓕)) (φ) (u v : Fin d → ℤ) :
    flowZ (translateFam g 𝓕) (translateFlow g φ) u v = flowZ 𝓕 φ (u + g) (v + g) := by
  have e : atomSet 𝓕 (u + g) = translate g (atomSet (translateFam g 𝓕) u) := by
    ext w
    obtain ⟨w, rfl⟩ : ∃ w', w' + g = w := ⟨w - g, by simp⟩
    rw [translate_mem, mem_atomSet h𝓕, mem_atomSet h𝓕']
    constructor
    · intro h S hS
      simpa only [translate_mem] using h _ hS
    · intro h S hS
      obtain ⟨S, rfl⟩ := exists_translate g S
      simpa only [translate_mem] using h S hS
  have hne : (atomSet (translateFam g 𝓕) u).Nonempty := ⟨u, atomSet_self h𝓕' u⟩
  unfold flowZ
  rw [e]
  simp only [translate_mem, inner_translate g hne, corrected_translate g h𝓕 h𝓕']
  rfl

/-! ### The Borel version -/

/-- Countable gluing: if `h` agrees with `f i` on `A i` and with `f₀` outside, it is measurable. -/
lemma measurable_glue {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι] {A : ι →
    Set X}
    (hA : ∀ i, MeasurableSet (A i)) {f : ι → X → Y} (hf : ∀ i, Measurable (f i)) {f₀ h : X → Y}
    (hf₀ : Measurable f₀) (h1 : ∀ i, ∀ x ∈ A i, h x = f i x) (h2 : ∀ x, (∀ i, x ∉ A i) → h x = f₀ x)
        :
    Measurable h := by
  intro s hs
  have : h ⁻¹' s = (⋃ i, A i ∩ f i ⁻¹' s) ∪ ((⋃ i, A i)ᶜ ∩ f₀ ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, not_exists]
    constructor
    · intro hx
      by_cases hi : ∃ i, x ∈ A i
      · obtain ⟨i, hi⟩ := hi
        exact Or.inl ⟨i, hi, by rwa [← h1 i x hi]⟩
      · push Not at hi
        exact Or.inr ⟨hi, by rwa [← h2 x hi]⟩
    · rintro (⟨i, hi, hx⟩ | ⟨hi, hx⟩)
      · rwa [h1 i x hi]
      · rwa [h2 x hi]
  rw [this]
  exact (MeasurableSet.iUnion fun i => (hA i).inter (hf i hs)).union
    ((MeasurableSet.iUnion hA).compl.inter (hf₀ hs))

section BorelVersion
variable {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X] {n : ℕ}

/-- The regions of the cover in the coordinates of `x`. -/
def fam (K : Cover d X n) (x : X) : Set (Finset (Fin d → ℤ)) :=
  {S | ∃ i, ∃ g : Fin d → ℤ, g +ᵥ x ∈ K.C i ∧ translate g (K.F i (g +ᵥ x)) = S}

lemma fam_measurable (hact : MeasurableAction d X) (K : Cover d X n) (S : Finset (Fin d → ℤ)) :
    MeasurableSet {x | S ∈ fam K x} := by
  have : {x | S ∈ fam K x} = ⋃ i, ⋃ g : Fin d → ℤ,
      (fun x : X => g +ᵥ x) ⁻¹' (K.C i ∩ {y | K.F i y = translate (-g) S}) := by
    ext x
    simp only [fam, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
    refine exists_congr fun i => exists_congr fun g => and_congr_right fun _ => ?_
    constructor
    · rintro rfl; ext v; simp [mem_translate]
    · intro h; rw [h]; ext v; simp [mem_translate]
  rw [this]
  exact .iUnion fun i => .iUnion fun g => hact g ((K.medC i).inter (K.medF i _))

lemma fam_translate (K : Cover d X n) (g : Fin d → ℤ) (x : X) :
    fam K (g +ᵥ x) = translateFam g (fam K x) := by
  ext S
  simp only [fam, translateFam, Set.mem_ofPred_eq, vadd_vadd]
  refine exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨h, h1, rfl⟩
    exact ⟨h + g, h1, by rw [translate_translate, add_comm g h]⟩
  · rintro ⟨h, h1, h2⟩
    refine ⟨h - g, by simpa using h1, ?_⟩
    rw [sub_add_cancel]
    ext v
    have := congrArg (v + g ∈ ·) h2
    simp only [mem_translate, add_sub_cancel_right, eq_iff_iff] at this
    rw [mem_translate, ← this]
    congr! 1; abel

lemma fam_good (hl : IsFree d X) (K : Cover d X n) (x : X) : Good (fam K x) where
  admissible := by
    rintro _ ⟨i, g, h, rfl⟩
    exact Admissible.translate ⟨(K.connected i _ h).preconnected, K.coconnected i _ h⟩ g
  covers u := by
    obtain ⟨i, y, hy, v, hv, e⟩ := K.covers (u +ᵥ x)
    have e' : (-v + u) +ᵥ x = y := by rw [← vadd_vadd, ← e, vadd_vadd]; simp
    refine ⟨_, ⟨i, -v + u, by rwa [e'], rfl⟩, ?_⟩
    rw [e', mem_translate]
    convert hv using 1; abel
  separated := by
    rintro _ ⟨i, g, h, rfl⟩ _ ⟨j, g', h', rfl⟩ u v w a1 a2 s1 s2
    have f1 : u - g ∈ BoundaryVertices (K.F i (g +ᵥ x)) :=
      ⟨v - u, a1.2, by rw [mem_translate, mem_translate] at s1; convert s1 using 3; abel⟩
    have f2 : u - g' ∈ BoundaryVertices (K.F j (g' +ᵥ x)) :=
      ⟨w - u, a2.2, by rw [mem_translate, mem_translate] at s2; convert s2 using 3; abel⟩
    obtain ⟨rfl, e⟩ := K.separated i j _ h _ h' _ f1 _ f2 0 (fun j => by simp)
      (by simp [vadd_vadd])
    have : g = g' := by
      have h0 : (-g' + g) +ᵥ x = x := by rw [← vadd_vadd, e, vadd_vadd]; simp
      have := hl _ _ h0
      rw [neg_add_eq_zero] at this; exact this.symm
    subst this; rfl

open Classical in
/-- The flow in the coordinates of `x`. -/
def orb (φ : (Fin d → ℤ) → X → ℝ) (x : X) (u v : Fin d → ℤ) : ℝ :=
  if IsStep (v - u) then φ (v - u) (u +ᵥ x) else 0

omit [MeasurableSpace X] in
lemma orb_translate (φ : (Fin d → ℤ) → X → ℝ) (g : Fin d → ℤ) (x : X) :
    orb φ (g +ᵥ x) = translateFlow g (orb φ x) := by
  funext u v
  have e : v + g - (u + g) = v - u := by abel
  unfold orb translateFlow
  beta_reduce
  by_cases h : IsStep (v - u)
  · rw [ite_eq_left h, ite_eq_left (by rwa [e]), e, vadd_vadd]
  · rw [ite_eq_right h, ite_eq_right (by rwa [e])]

lemma orb_measurable (hact : MeasurableAction d X) {φ : (Fin d → ℤ) → X → ℝ} (hφ : ∀ g,
    Measurable (φ g)) :
    Measurable (orb φ) := by
  refine measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v => ?_
  by_cases h : IsStep (v - u)
  · simp only [orb, h, ite_true]; exact (hφ _).comp (hact u)
  · simp only [orb, h, ite_false]; exact measurable_const

omit [MeasurableSpace X] in
lemma orb_div (φ : (Fin d → ℤ) → X → ℝ) (x : X) (u : Fin d → ℤ) :
    ∑ g ∈ steps d, orb φ x u (u + g) = divergence φ (u +ᵥ x) := by
  refine Finset.sum_congr rfl fun g hg => ?_
  simp [orb, mem_steps.mp hg]

omit [MeasurableSpace X] in
lemma orb_isFlow {φ : (Fin d → ℤ) → X → ℝ} (ha : Antisymm φ) {f : X → ℤ}
    (hf : ∀ x, divergence φ x = f x) (x : X) : IsFlow (orb φ x) where
  anti u v := by
    by_cases h : IsStep (v - u)
    · simp only [orb, h, isStep_comm.mp h, ite_true]
      rw [ha, neg_sub, vadd_vadd, sub_add_cancel]
    · have h' : ¬ IsStep (u - v) := fun h' => h (isStep_comm.mp h')
      simp only [orb, h, h', ite_false, neg_zero]
  support u v h := by by_contra hn; exact h (by simp [orb, hn])
  integral u := ⟨f (u +ᵥ x), by rw [orb_div, hf]⟩

/-- **Lemma 5.4 (Borel integral flow).** -/
theorem exists_borel_integral_flow {d n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin d → ℤ) X] (hact : MeasurableAction d X) (hl : IsFree d X)
    (K : Cover d X n) {f : X → ℤ} {φ : (Fin d → ℤ) → X → ℝ} {c : ℝ}
    (hφ : ∀ g, Measurable (φ g)) (hc : ∀ g x, |φ g x| ≤ c) (ha : Antisymm φ)
    (hf : ∀ x, (f x : ℝ) = divergence φ x) :
    ∃ (ψ : (Fin d → ℤ) → X → ℤ) (N : ℕ), (∀ g, Measurable (ψ g)) ∧ (∀ g x, |ψ g x| ≤ N) ∧
      Antisymm ψ ∧ ∀ x, f x = divergence ψ x := by
  classical
  replace hf := fun x => (hf x).symm
  have hB := fam_good hl K
  have ho := orb_measurable hact hφ
  have hF := orb_isFlow ha hf
  -- measurability of the flow corrected on the boundaries
  have m1 : ∀ u v w, Measurable fun x => total (fam K x) (orb φ x) u v w := fun u v w => by
    refine measurable_glue (ι := {S : Finset (Fin d → ℤ) // Cuts S u v w})
      (A := fun S => {x | S.1 ∈ fam K x}) (fun S => fam_measurable hact K S)
      (f := fun S x => corr S.1 (orb φ x) u v w) (fun S => (measurable_corr _ _ _ _).comp ho)
      (f₀ := fun _ => 0) measurable_const (fun S x hx => total_eq (hB x) hx S.2 _) fun x hx => ?_
    exact total_zero (fun ⟨S, hS, hc⟩ => hx ⟨S, hc⟩ hS) _
  have m2 : Measurable fun x => corrected (fam K x) (orb φ x) :=
    measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v =>
      ((measurable_pi_apply v).comp ((measurable_pi_apply u).comp ho)).add
        (Finset.measurable_sum _ fun g _ => m1 u v (u + g))
  have m3 : ∀ S : Finset (Fin d → ℤ), MeasurableSet {x | atomSet (fam K x) 0 = S} := fun S => by
    have : {x | atomSet (fam K x) 0 = S} = ⋂ v : Fin d → ℤ,
        {x | v ∈ S ↔ ∀ T : Finset (Fin d → ℤ), T ∈ fam K x → (0 ∈ T ↔ v ∈ T)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_atomSet (hB x)]
      exact forall_congr' fun v => Iff.comm
    rw [this]
    refine .iInter fun v => ?_
    have m : MeasurableSet {x | ∀ T : Finset (Fin d → ℤ), T ∈ fam K x → (0 ∈ T ↔ v ∈ T)} := by
      simp only [Set.ofPred_forall]
      refine .iInter fun T => ?_
      by_cases h : (0 ∈ T ↔ v ∈ T)
      · simp only [h, implies_true, Set.ofPred_true]; exact .univ
      · simp only [h, imp_false]; exact (fam_measurable hact K T).compl
    by_cases h : v ∈ S
    · simpa only [h, true_iff] using m
    · simp only [h, false_iff]; exact m.compl
  have m4 : ∀ g, Measurable fun x => flowZ (fam K x) (orb φ x) 0 g := fun g => by
    refine measurable_glue (A := fun S : Finset (Fin d → ℤ) => {x | atomSet (fam K x) 0 = S}) m3
      (f := fun S x => if g ∈ S then inner S (corrected (fam K x) (orb φ x)) 0 g else
        ⌊corrected (fam K x) (orb φ x) 0 g⌋) (fun S => ?_) (f₀ := fun _ => 0) measurable_const
      (fun S x hx => ?_) fun x hx => absurd rfl (hx _)
    · by_cases h : g ∈ S
      · simp only [h, ite_true]; exact (measurable_inner S 0 g).comp m2
      · simp only [h, ite_false]
        exact ((measurable_pi_apply g).comp ((measurable_pi_apply 0).comp m2)).floor
    · have hx : atomSet (fam K x) 0 = S := hx
      simp only [flowZ, hx]
  have ok := fun x => flowZ_spec (hB x) (hF x)
  refine ⟨fun g x => flowZ (fam K x) (orb φ x) 0 g, ⌈|c| + (6 * (steps d).card + 1)⌉₊, m4,
    fun g x => ?_, fun g x => ?_, fun x => ?_⟩
  · by_cases hg : IsStep g
    swap
    · simp [(ok x).2.2.1 0 g (by simpa using hg)]
    have h1 := abs_le.mp ((ok x).2.1 0 g)
    have h2 := abs_le.mp ((hc g x).trans (le_abs_self c))
    have h3 : orb φ x 0 g = φ g x := by simp [orb, hg]
    have h4 := Nat.le_ceil (|c| + (6 * ((steps d).card : ℝ) + 1))
    rw [h3] at h1
    have : |(flowZ (fam K x) (orb φ x) 0 g : ℝ)| ≤
        (⌈|c| + (6 * ((steps d).card : ℝ) + 1)⌉₊ : ℝ) := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact_mod_cast this
  · have h1 : Good (translateFam g (fam K x)) := by rw [← fam_translate]; exact hB _
    change flowZ (fam K x) (orb φ x) 0 g = -flowZ (fam K (g +ᵥ x)) (orb φ (g +ᵥ x)) 0 (-g)
    rw [fam_translate, orb_translate, flowZ_translate g (hB x) h1, (ok x).1]
    simp
  · have h1 := (ok x).2.2.2 0
    rw [orb_div, zero_vadd, hf] at h1
    simp only [zero_add] at h1
    simp only [divergence]
    exact_mod_cast h1.symm

end BorelVersion

end MarksUnger
