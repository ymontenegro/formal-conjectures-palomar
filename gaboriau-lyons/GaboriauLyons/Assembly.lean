/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.EdgeProbabilities
public import GaboriauLyons.Lifting
public import GaboriauLyons.Bernoulli

@[expose] public section

/-!
# Assembly

The percolation is defined on `Γ → I`, and the previous steps are applied to it.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal unitInterval symmDiff

namespace GaboriauLyons

attribute [local instance] shiftAct

/-- The theorem follows from the kernel and weight, the free action and the labels. -/
theorem exists_action_of_steps (hK : GreenWeightStatement) (hC : FreeActionStatement)
    (hL : LabelStatement) (Γ : Type) [Group Γ] [Countable Γ] (hna : ¬ Amenable Γ) :
    ∃ a : FreeGroup (Fin 2) →* Equiv.Perm (Γ → I), IsFreeErgodicAction (bernoulliMeasure Γ) a ∧
      ∀ᵐ x ∂(bernoulliMeasure Γ), ∀ g, ∃ h : Γ, a g x = shift h x := by
  classical
  obtain ⟨G, w, C, hCt, hGt, hGs, hGi, hw, hGw⟩ := hK Γ hna
  set μ := bernoulliMeasure Γ with hμ
  obtain ⟨e, he1, heinj, hGe⟩ := exists_enum hGt hGi
  -- level `0` provides the bridges, level `n + 1` is the stage `n` of the tower
  obtain ⟨p, κ, hp1, hpi, hκ, hker⟩ := exists_prob hCt hGt hGs hGw heinj hGe
  let γ : ℕ × ℕ → Γ := fun c => e c.2
  -- labels and open edges
  obtain ⟨ℓ, hm, hi, hl, hg⟩ := hL (ℕ × ℕ) ⟨(0, 0)⟩
  let J : ℕ × ℕ → Set I := fun c => {t | ENNReal.ofReal t ≤ p c}
  have mJ : ∀ c, MeasurableSet (J c) := fun c => (vol_le (hp1 c)).1
  let O : ℕ × ℕ → Set (Γ → I) := fun c => lab ℓ (1, c) ⁻¹' J c
  have mO : ∀ c, MeasurableSet (O c) := fun c => lab_meas hm _ (mJ c)
  have hOp : ∀ c, μ (O c) = p c := fun c => by
    rw [← Measure.map_apply (lab_meas hm _) (mJ c), lab_law hm hl]; exact (vol_le (hp1 c)).2
  have hlind := lab_indep (Γ := Γ) hm hi hl
  have hshl : ∀ (g : Γ) (c : ℕ × ℕ) (x : Γ → I), lab ℓ (1, c) (g • x) = lab ℓ (g⁻¹, c) x :=
    fun g c x => by simp only [lab, smul_eval, mul_one]
  -- the edges that are not bridges have finite total measure
  have hind : ∀ F : Finset ((ℕ × ℕ) × Γ), μ (⋂ q ∈ F, {x | q.2 • x ∈ O q.1}) ≤ ∏ q ∈ F, p q.1 := by
    intro F
    let τ : (ℕ × ℕ) × Γ → Γ × (ℕ × ℕ) := fun q => (q.2⁻¹, q.1)
    have hτ : Function.Injective τ := fun a b h => by
      simp only [τ, Prod.mk.injEq, inv_inj] at h; exact Prod.ext h.2 h.1
    have h := (hlind.precomp hτ).measure_inter_preimage_eq_mul F (sets := fun q => J q.1)
      fun q _ => mJ q.1
    have e1 : ∀ q : (ℕ × ℕ) × Γ, {x : Γ → I | q.2 • x ∈ O q.1} =
        lab ℓ (τ q) ⁻¹' J q.1 := fun q => by
      ext x; change lab ℓ (1, q.1) (q.2 • x) ∈ J q.1 ↔ _; rw [hshl]; rfl
    simp only [e1]
    refine h.le.trans (Finset.prod_le_prod fun q _ => ?_)
    rw [← Measure.map_apply (lab_meas hm _) (mJ _), lab_law hm hl, (vol_le (hp1 _)).2]
  have hNB := tsum_measure_nonBridge_le (μ := μ) γ (fun c => he1 c.2) O p hind w
    (hw 1).1 (hw 1).2 hker
  have hNBt : ∑' c, μ {x | x ∈ O c ∧ NonBridge γ O c x} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hNB
    simp only [pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hκ).ne')
      (ENNReal.pow_ne_top hκ.ne_top)
  -- measurable bridges of level `0`, of infinite total measure
  let NB : ℕ → Set (Γ → I) := fun j => {x | x ∈ O (0, j) ∧ NonBridge γ O (0, j) x}
  let E : ℕ → Set (Γ → I) := fun j => O (0, j) \ toMeasurable μ (NB j)
  have mE : ∀ j, MeasurableSet (E j) := fun j => (mO _).diff (measurableSet_toMeasurable _ _)
  have hE1 : 1 ≤ ∑' j, μ (E j) := by
    have h1 : ∑' j, p (0, j) ≤ ∑' j, μ (E j) + ∑' j, μ (NB j) := by
      rw [← tsum_add]
      refine tsum_le_tsum fun j => ?_
      rw [← hOp, ← measure_toMeasurable (NB j)]
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases h : x ∈ toMeasurable μ (NB j)
      exacts [Or.inr h, Or.inl ⟨hx, h⟩]
    have h2 : ∑' j, μ (NB j) ≠ ∞ := ne_top_of_le_ne_top hNBt
      (tsum_comp_le_tsum_of_injective (f := fun j : ℕ => ((0, j) : ℕ × ℕ))
        (fun a b h => (Prod.mk.inj h).2) fun c => μ {x | x ∈ O c ∧ NonBridge γ O c x})
    rw [hpi] at h1
    have : ∑' j, μ (E j) = ∞ := by
      by_contra hne; exact ENNReal.add_ne_top.2 ⟨hne, h2⟩ (top_le_iff.1 h1)
    rw [this]; exact le_top
  -- filtrations and tower
  let A : ℕ → Set (ℕ × ℕ) := fun n => {c | c.1 ≤ n}
  let B : ℕ → ℕ → Set (ℕ × ℕ) := fun n i => {c | c.1 ≤ n ∨ c.1 = n + 1 ∧ c.2 < i}
  have hA : Monotone A := fun a b h c hc => le_trans (show c.1 ≤ a from hc) h
  have hAU : ⋃ n, A n = univ := eq_univ_of_forall fun c => mem_iUnion.2 ⟨c.1, le_refl c.1⟩
  have hB0 : ∀ n, B n 0 = A n := fun n => by ext c; simp [A, B]
  have hBA : ∀ n i, B n i ⊆ A (n + 1) := fun n i c hc => by
    rcases hc with h | h
    exacts [Nat.le_succ_of_le h, h.1.le]
  have hstage : ∀ n, Stage μ (sig ℓ (A n)) (sig ℓ (A (n + 1))) (fun j => O (n + 1, j)) e := by
    intro n
    have h := stage_of_mixing (μ := μ) (sig ℓ (A (n + 1))) shift_mp (fun i => sig ℓ (B n i))
      (fun i j hij => sig_mono fun c hc => hc.imp_right fun h => ⟨h.1, h.2.trans_le hij⟩)
      (fun i => sig_le hm _) (fun i g s hs => sig_inv _ g s hs) e (fun j => p (n + 1, j))
      (fun j => O (n + 1, j))
      (fun i => sig_lab (ℓ := ℓ) (A := B n (i + 1)) (q := ((1 : Γ), (n + 1, i)))
        (Or.inr ⟨rfl, Nat.lt_succ_self i⟩) (mJ _))
      (fun i s hs => by
        have hd : Disjoint (B n i) {(n + 1, i)} := by
          refine disjoint_singleton_right.2 ?_
          rintro (h | h)
          exacts [absurd h (Nat.not_succ_le_self n), lt_irrefl _ h.2]
        rw [← hOp (n + 1, i)]
        exact (Indep_iff _ _ _).1 (sig_indep hm hi hl hd) _ _ hs
          (sig_lab (ℓ := ℓ) (A := {(n + 1, i)}) (q := ((1 : Γ), (n + 1, i))) rfl (mJ _)))
      (fun S T hS hT hS0 hT0 => by
        obtain ⟨c, hc, F, hF⟩ := shift_mixing hS hT hS0 hT0
        by_contra hne
        have hfin : (e ⁻¹' (F : Set Γ)).Finite := F.finite_toSet.preimage heinj.injOn
        have hle := tsum_le_add_sum (f := fun j => c * p (n + 1, j))
          (g := fun j => μ (S ∩ (e j • ·) ⁻¹' T) * p (n + 1, j)) hfin.toFinset fun j hj => by
            have : e j ∉ F := fun h => hj (hfin.mem_toFinset.2 h)
            exact mul_le_mul_left (hF _ this) _
        rw [ENNReal.tsum_mul_left, hpi, ENNReal.mul_top hc] at hle
        have hct : c ≠ ∞ := by
          obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset hfin.toFinset
          exact ne_top_of_le_ne_top (measure_ne_top _ _)
            (hF (e j) fun h => hj (hfin.mem_toFinset.2 h))
        exact ENNReal.add_ne_top.2 ⟨hne, ENNReal.sum_ne_top.2 fun j _ =>
          ENNReal.mul_ne_top hct (ne_top_of_le_ne_top ENNReal.one_ne_top (hp1 _))⟩
          (top_le_iff.1 hle))
      (fun i => sig_mono (hBA n i))
    simp only [hB0] at h
    exact h
  have hatom : ∃ f : (Γ → I) → ℝ, Measurable[sig ℓ (A 0)] f ∧ ∀ c, μ (f ⁻¹' {c}) = 0 := by
    refine ⟨fun x => (lab ℓ (1, (0, 0)) x : ℝ),
      measurable_subtypeVal.comp (sig_lab (ℓ := ℓ) (A := A 0) (q := ((1 : Γ), (0, 0)))
        (le_refl 0)), fun c => ?_⟩
    have hs : ({t : I | (t : ℝ) = c}).Subsingleton := fun a ha b hb =>
      Subtype.ext ((show (a : ℝ) = c from ha).trans (show (b : ℝ) = c from hb).symm)
    have ms : MeasurableSet {t : I | (t : ℝ) = c} := hs.measurableSet
    change μ (lab ℓ (1, (0, 0)) ⁻¹' {t : I | (t : ℝ) = c}) = 0
    rw [← Measure.map_apply (lab_meas hm _) ms, lab_law hm hl]
    exact hs.measure_zero _
  obtain ⟨T, hTe, hTc⟩ := tower Γ (Γ → I) μ shift_mp (fun n => sig ℓ (A n))
    (fun a b h => sig_mono (hA h)) (fun n => sig_le hm _) (fun n g s hs => sig_inv _ g s hs) hatom
    (fun s hs ε hε => sig_dense hg hm hA hAU hs hε) (fun n j => O (n + 1, j)) (fun _ j => e j)
    hstage
  -- bridges in `X` and the free action
  have hbr : Bridges μ T E e := by
    filter_upwards [shift_free (Γ := Γ)] with x hx c hxc hlink
    exact hxc.2 (subset_toMeasurable _ _ ⟨hxc.1,
      nonBridge_of_link (O := O) (fun c => sdiff_subset) hTc hx hlink⟩)
  obtain ⟨a, ha, -, ho⟩ := hC Γ (Γ → I) μ shift_mp T hTe
    (Filter.Eventually.of_forall fun x => Connected.orbit (hTc x)) ℕ E e mE hE1 hbr
  exact ⟨a, ha, ho⟩

end GaboriauLyons
