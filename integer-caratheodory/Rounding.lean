module

public import BasicOptimum

/-! # Parte fraccionaria, residuo entero y recuento del soporte -/

@[expose] public section

noncomputable section
namespace CFS
open Finset

variable {ι κ : Type*} [Fintype κ] {a : κ → ι → ℤ}

def whole (y : κ → ℝ) (i : κ) : ℕ := ⌊y i⌋₊

/-- Si el soporte está vacío se usa directamente la dimensión positiva. -/
lemma fractional_sum_lt {y : κ → ℝ} {n : ℕ} (hn : 0 < n)
    (hc : (supportR y).card ≤ n) :
    (∑ i, (y i - (whole y i : ℝ))) < (n : ℝ) := by
  have hs : ∑ i ∈ supportR y, (y i - (whole y i : ℝ)) = ∑ i, (y i - (whole y i : ℝ)) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_supportR, not_not] at hi
    simp [whole, hi]
  rw [← hs]
  rcases (supportR y).eq_empty_or_nonempty with he | he
  · rw [he, sum_empty]
    exact_mod_cast hn
  · calc
      _ < ∑ _i ∈ supportR y, (1 : ℝ) := by
        apply sum_lt_sum_of_nonempty he
        intro i _
        exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (y i))
      _ = ((supportR y).card : ℝ) := by simp
      _ ≤ (n : ℝ) := by exact_mod_cast hc

/-- Se pueden suprimir las columnas nulas también en la descomposición entera. -/
private lemma integer_clean (hh : IsHilbertBasis a) (r : ι → ℤ)
    (hr : InRealCone a (realVec r)) :
    ∃ z : κ → ℕ, (∑ i, z i • a i) = r ∧ ∀ i, realVec (a i) = 0 → z i = 0 := by
  classical
  obtain ⟨z, rfl⟩ := hh r hr
  refine ⟨fun i => if realVec (a i) = 0 then 0 else z i, ?_, fun i hi => ite_eq_left hi⟩
  apply sum_congr rfl
  intro i _
  by_cases hi : realVec (a i) = 0
  · have ha : a i = 0 := by
      ext j
      simpa using congrFun hi j
    simp [ha]
  · simp [hi]

/-- Cualquier descomposición entera del residuo que omite las columnas nulas
usa menos de n términos contando multiplicidad. -/
lemma residual_bound {w : ι → ℤ} {y : κ → ℝ} (hn : 0 < coneDim a)
    (hy : Feasible a (realVec w) y) (hc : (supportR y).card ≤ coneDim a)
    (hmax : ∀ v, Feasible a (realVec w) v → (∑ i, v i) ≤ ∑ i, y i)
    (z : κ → ℕ) (hz : (∑ i, z i • a i) = w - ∑ i, whole y i • a i)
    (hclean : ∀ i, realVec (a i) = 0 → z i = 0) :
    (∑ i, z i) < coneDim a := by
  let v (i : κ) : ℝ := (z i : ℝ) + (whole y i : ℝ)
  have hv : Feasible a (realVec w) v := by
    refine ⟨fun i => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
    · intro i hi
      simp [v, whole, hclean i hi, hy.clean i hi]
    · have h := congrArg realVec (sub_add_cancel w (∑ i, whole y i • a i))
      rw [← hz] at h
      simpa only [map_add, map_sum, map_nsmul, v, add_smul, sum_add_distrib,
        Nat.cast_smul_eq_nsmul] using h
  have hsum := hmax v hv
  simp only [v, sum_add_distrib] at hsum
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply lt_of_le_of_lt _ (fractional_sum_lt hn hc)
  rw [sum_sub_distrib, le_sub_iff_add_le]
  exact hsum

/-- La parte fraccionaria da una representación real no negativa de un punto entero. -/
lemma round_optimum {w : ι → ℤ} {y : κ → ℝ} (hh : IsHilbertBasis a)
    (hn : 0 < coneDim a) (hy : Feasible a (realVec w) y) (hc : (supportR y).card ≤ coneDim a)
    (hmax : ∀ v, Feasible a (realVec w) v → (∑ i, v i) ≤ ∑ i, y i) :
    ∃ z : κ → ℕ, (∑ i, (z i + whole y i) • a i) = w ∧ (∑ i, z i) < coneDim a := by
  let r := w - ∑ i, whole y i • a i
  have hr : InRealCone a (realVec r) := by
    refine ⟨fun i => y i - (whole y i : ℝ), fun i => sub_nonneg.mpr (Nat.floor_le (hy.nonneg i)), ?_⟩
    simp only [r, sub_smul, sum_sub_distrib, hy.repr, map_sub, map_sum, map_nsmul,
      Nat.cast_smul_eq_nsmul]
  obtain ⟨z, hz, hclean⟩ := integer_clean hh r hr
  refine ⟨z, ?_, residual_bound hn hy hc hmax z hz hclean⟩
  simp only [add_smul, sum_add_distrib, hz, r, sub_add_cancel]

lemma combined_support (y : κ → ℝ) (z : κ → ℕ) :
    (univ.filter (fun i => z i + whole y i ≠ 0)).card ≤ (supportR y).card + ∑ i, z i := by
  classical
  let t := univ.filter fun i => z i ≠ 0
  have hsub : univ.filter (fun i => z i + whole y i ≠ 0) ⊆ supportR y ∪ t := by
    intro i hi
    by_cases h : y i = 0
    · apply mem_union_right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro hz
      exact (mem_filter.mp hi).2 (by simp [hz, whole, h])
    · exact mem_union_left _ ((mem_supportR _ _).mpr h)
  have ht : t.card ≤ ∑ i, z i := by
    calc
      _ = ∑ _i ∈ t, 1 := card_eq_sum_ones _
      _ ≤ ∑ i ∈ t, z i := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
      _ ≤ ∑ i, z i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

end CFS
