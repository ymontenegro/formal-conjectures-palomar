module

public import Statement
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Existencia algebraica de un máximo con soporte independiente -/

@[expose] public section

noncomputable section
namespace CFS
open Finset

variable {ι κ : Type*} [Fintype κ] {a : κ → ι → ℤ} {x : ι → ℝ}

def supportR (y : κ → ℝ) : Finset κ := univ.filter (fun i => y i ≠ 0)

@[simp] lemma mem_supportR (y : κ → ℝ) (i : κ) : i ∈ supportR y ↔ y i ≠ 0 := by
  simp [supportR]

/-- Al optimizar, los coeficientes de columnas nulas se fijan en cero. -/
structure Feasible (a : κ → ι → ℤ) (x : ι → ℝ) (y : κ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ y i
  clean : ∀ i, realVec (a i) = 0 → y i = 0
  repr : ∑ i, y i • realVec (a i) = x

lemma feasible_of_mem (h : InRealCone a x) : ∃ y, Feasible a x y := by
  classical
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨fun i => if realVec (a i) = 0 then 0 else y i, ?_, ?_, ?_⟩
  · intro i
    split
    · exact le_rfl
    · exact hy i
  · intro i hi
    exact ite_eq_left hi
  · apply sum_congr rfl
    intro i _
    by_cases hi : realVec (a i) = 0 <;> simp [hi]

/-- Una combinación nula no negativa solo puede usar columnas nulas.
Se separa cada sumando del resto y se aplica la definición geométrica. -/
private lemma pointed_relation (hp : ConePointed a) (d : κ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hz : ∑ i, d i • realVec (a i) = 0)
    (i : κ) (hi : d i ≠ 0) : realVec (a i) = 0 := by
  classical
  apply (smul_eq_zero_iff_right hi).mp
  apply hp
  · refine ⟨fun j => if j = i then d j else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact hd j
      · exact le_rfl
    · simp [ite_smul]
  · refine ⟨fun j => if j ∈ univ.erase i then d j else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact hd j
      · exact le_rfl
    · simp only [ite_smul, zero_smul, Fintype.sum_ite_mem]
      exact eq_neg_of_add_eq_zero_right ((add_sum_erase univ
        (fun j => d j • realVec (a j)) (mem_univ i)).trans hz)

variable {y : κ → ℝ}

/-- Orientar una dependencia de modo que al restarla no baje el objetivo.
El carácter apuntado garantiza que hay un coeficiente positivo que limitará el paso. -/
private lemma descent_direction (hp : ConePointed a) (hy : Feasible a x y)
    (hdep : ¬ LinearIndepOn ℝ (realVec ∘ a) (supportR y)) :
    ∃ d : κ → ℝ, (∀ i, y i = 0 → d i = 0) ∧
      (∑ i, d i • realVec (a i)) = 0 ∧ (∑ i, d i) ≤ 0 ∧ ∃ i, 0 < d i := by
  classical
  obtain ⟨f, hf, j, hj, hfj⟩ := not_linearIndepOn_finset_iff.mp hdep
  let g (i : κ) := if i ∈ supportR y then f i else 0
  have hg : ∀ i, y i = 0 → g i = 0 := by
    intro i hi
    simp [g, hi]
  have hgz : ∑ i, g i • realVec (a i) = 0 := by
    simpa only [g, ite_smul, zero_smul, Fintype.sum_ite_mem, Function.comp_apply] using hf
  have hgj : g j ≠ 0 := by simpa only [g, ite_eq_left hj] using hfj
  have hex : ∃ d : κ → ℝ, (∀ i, y i = 0 → d i = 0) ∧
      (∑ i, d i • realVec (a i)) = 0 ∧ (∑ i, d i) ≤ 0 ∧ d j ≠ 0 := by
    rcases le_total (∑ i, g i) 0 with h | h
    · exact ⟨g, hg, hgz, h, hgj⟩
    · exact ⟨fun i => -g i, fun i hi => by simp [hg i hi],
        by simp [neg_smul, sum_neg_distrib, hgz], by simpa [sum_neg_distrib] using h, neg_ne_zero.mpr hgj⟩
  obtain ⟨d, hd, hdz, hs, hj'⟩ := hex
  refine ⟨d, hd, hdz, hs, ?_⟩
  by_contra! h
  have hz := pointed_relation hp (fun i => -d i) (fun i => neg_nonneg.mpr (h i))
    (by simp [neg_smul, sum_neg_distrib, hdz]) j (neg_ne_zero.mpr hj')
  exact hj' (hd j (hy.clean j hz))

/-- Paso máximo en la dirección elegida. Alguna coordenada positiva se anula. -/
private lemma shrink (hp : ConePointed a) (hy : Feasible a x y)
    (hdep : ¬ LinearIndepOn ℝ (realVec ∘ a) (supportR y)) :
    ∃ z, Feasible a x z ∧ (∑ i, y i) ≤ ∑ i, z i ∧
      (supportR z).card < (supportR y).card := by
  obtain ⟨d, hd, hdz, hs, j, hj⟩ := descent_direction hp hy hdep
  let p := univ.filter fun i => 0 < d i
  obtain ⟨k, hk, hmin⟩ := p.exists_min_image (fun i => y i / d i)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hdk := (mem_filter.mp hk).2
  let t := y k / d k
  have ht : 0 ≤ t := div_nonneg (hy.nonneg k) hdk.le
  let z (i : κ) := y i - t * d i
  have hz : ∀ i, y i = 0 → z i = 0 := by
    intro i hi
    simp [z, hd i hi, hi]
  refine ⟨z, ⟨?_, fun i hi => hz i (hy.clean i hi), ?_⟩, ?_, ?_⟩
  · intro i
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (d i) with h | h
    · exact (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht h).trans (hy.nonneg i)
  · simp only [z, sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum, hdz, hy.repr,
      smul_zero, sub_zero]
  · simp only [z, sum_sub_distrib, ← Finset.mul_sum]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hs))
  · apply card_lt_card
    refine ⟨fun i hi => (mem_supportR _ _).mpr (fun h => (mem_supportR _ _).mp hi (hz i h)), ?_⟩
    intro h
    have hky : k ∈ supportR y := (mem_supportR _ _).mpr (fun he => hdk.ne' (hd k he))
    exact (mem_supportR _ _).mp (h hky) (by simp [z, t, div_mul_cancel₀ _ hdk.ne'])

/-- De cada representación factible se obtiene otra de soporte independiente
y objetivo al menos tan grande. -/
private lemma improve (hp : ConePointed a) (hy : Feasible a x y) :
    ∃ z, Feasible a x z ∧ LinearIndepOn ℝ (realVec ∘ a) (supportR z) ∧
      (∑ i, y i) ≤ ∑ i, z i := by
  classical
  let P (n : ℕ) := ∃ z, Feasible a x z ∧ (∑ i, y i) ≤ ∑ i, z i ∧ (supportR z).card = n
  have ex : ∃ n, P n := ⟨_, y, hy, le_rfl, rfl⟩
  obtain ⟨z, hz, hs, hc⟩ := Nat.find_spec ex
  refine ⟨z, hz, ?_, hs⟩
  by_contra hdep
  obtain ⟨u, hu, hsu, hcu⟩ := shrink hp hz hdep
  exact Nat.find_min ex (hcu.trans_eq hc) ⟨u, hu, hs.trans hsu, rfl⟩

/-- En un soporte independiente hay a lo más una representación de cada punto. -/
private lemma same_support {z : κ → ℝ} (hy : Feasible a x y) (hz : Feasible a x z)
    (hi : LinearIndepOn ℝ (realVec ∘ a) (supportR y)) (he : supportR y = supportR z) :
    y = z := by
  have hzero (i : κ) (h : i ∉ supportR y) : y i - z i = 0 := by
    have h' : i ∉ supportR z := he ▸ h
    simp only [mem_supportR, not_not] at h h'
    simp [h, h']
  have hrel : ∑ i ∈ supportR y, (y i - z i) • (realVec ∘ a) i = 0 := by
    rw [sum_subset (subset_univ _) (fun i _ h => by rw [hzero i h, zero_smul])]
    simp only [Function.comp_apply, sub_smul, sum_sub_distrib, hy.repr, hz.repr, sub_self]
  funext i
  apply sub_eq_zero.mp
  by_cases h : i ∈ supportR y
  · exact linearIndepOn_finset_iff.mp hi (fun j => y j - z j) hrel i h
  · exact hzero i h

private lemma support_le_rank [Fintype ι]
    (hi : LinearIndepOn ℝ (realVec ∘ a) (supportR y)) : (supportR y).card ≤ coneDim a := by
  let v : (supportR y) → ι → ℝ := fun i => realVec (a i.val)
  have hv : LinearIndependent ℝ v := hi
  have hsub : Set.range v ⊆ Set.range (realVec ∘ a) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  rw [← Fintype.card_coe, ← finrank_span_eq_card hv]
  exact Submodule.finrank_mono (Submodule.span_mono hsub)

/-- Las representaciones básicas son finitas por la unicidad en cada soporte.
El máximo sobre ellas domina todas las representaciones sin columnas nulas. -/
theorem basic_optimum [Fintype ι] (hp : ConePointed a) (hx : InRealCone a x) :
    ∃ y, Feasible a x y ∧ (supportR y).card ≤ coneDim a ∧
      ∀ z, Feasible a x z → (∑ i, z i) ≤ ∑ i, y i := by
  classical
  let B : Set (κ → ℝ) := {y | Feasible a x y ∧ LinearIndepOn ℝ (realVec ∘ a) (supportR y)}
  have hB : B.Finite := by
    apply Set.Finite.of_injOn (f := supportR) (t := Set.univ)
      (fun _ _ => Set.mem_univ _) _ Set.finite_univ
    exact fun _ hu _ hv he => same_support hu.1 hv.1 hu.2 he
  obtain ⟨u, hu⟩ := feasible_of_mem hx
  obtain ⟨v, hv, hi, _⟩ := improve hp hu
  obtain ⟨y, hy, hmax⟩ := hB.toFinset.exists_max_image (fun y => ∑ i, y i)
    (hB.toFinset_nonempty.mpr ⟨v, hv, hi⟩)
  obtain ⟨hyf, hyi⟩ := hB.mem_toFinset.mp hy
  refine ⟨y, hyf, support_le_rank hyi, ?_⟩
  intro z hz
  obtain ⟨z', hz', hi', hs⟩ := improve hp hz
  exact hs.trans (hmax z' (hB.mem_toFinset.mpr ⟨hz', hi'⟩))

end CFS
