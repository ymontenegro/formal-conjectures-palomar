/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.PiecewiseEquiv
public import GaboriauLyons.FreeWords
public import GaboriauLyons.Steps

@[expose] public section

/-!
# Greedy matching of points and edges

Each `y ∈ X` receives an edge `(c, x)` of its own, with `x` in the `T`-orbit of `y`, and a target of
its own in the `T`-orbit of `γ c • x`.
-/

open MeasureTheory Set Function
open scoped ENNReal

namespace GaboriauLyons

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma mp_zpow {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving ((T.toEquiv : Equiv.Perm X) ^ k) μ μ := by
  have hs : MeasurePreserving T.symm μ μ := hT.symm T
  induction k using Int.induction_on with
  | zero => simpa using MeasurePreserving.id μ
  | succ n ih => rw [zpow_add_one]; exact ih.comp hT
  | pred n ih => rw [zpow_sub_one]; exact ih.comp hs

/-- A set of positive measure meets almost every orbit of an ergodic transformation. -/
lemma ae_exists_zpow {T : X ≃ᵐ X} (hT : Ergodic T μ) {A : Set X} (hA : MeasurableSet A)
    (h0 : μ A ≠ 0) : ∀ᵐ x ∂μ, ∃ k : ℤ, ((T.toEquiv : Equiv.Perm X) ^ k) x ∈ A := by
  set P : Equiv.Perm X := T.toEquiv
  let S : Set X := ⋃ k : ℤ, (P ^ k) ⁻¹' A
  have hS : MeasurableSet S :=
    .iUnion fun k => (mp_zpow hT.toMeasurePreserving k).measurable hA
  have hinv : T ⁻¹' S = S := by
    ext x
    simp only [S, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [zpow_add_one]; exact hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      have : (P ^ (k - 1)) (T x) = (P ^ k) x := by
        rw [show T x = P x from rfl, ← Equiv.Perm.mul_apply, ← zpow_add_one, sub_add_cancel]
      rwa [this]
  rcases hT.toPreErgodic.measure_self_or_compl_eq_zero hS.nullMeasurableSet
    (by rw [hinv]) with h | h
  · refine absurd (measure_mono_null ?_ h) h0
    exact fun x hx => mem_iUnion.2 ⟨0, by simpa using hx⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
    simpa [S] using hx

/-- An ergodic transformation of a space without atoms is aperiodic. -/
lemma ae_aperiodic [StandardBorelSpace X] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ) :
    ∀ᵐ x ∂μ, ∀ n : ℤ, ((T.toEquiv : Equiv.Perm X) ^ n) x = x → n = 0 := by
  set P : Equiv.Perm X := T.toEquiv with hP
  have key : ∀ n : ℕ, ∀ᵐ x ∂μ, (P ^ (n + 1)) x ≠ x := by
    intro n
    have hm : ∀ k : ℕ, Measurable (P ^ k) := fun k => by
      simpa using (mp_zpow hT.toMeasurePreserving (k : ℤ)).measurable
    let S : Set X := {x | (P ^ (n + 1)) x = x}
    have hS : MeasurableSet S := measurableSet_eq_fun (hm _) measurable_id
    have hinv : T ⁻¹' S = S := by
      ext x
      change (P ^ (n + 1)) (P x) = P x ↔ _
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply,
        P.injective.eq_iff]
      rfl
    rcases hT.toPreErgodic.measure_self_or_compl_eq_zero hS.nullMeasurableSet (by rw [hinv])
      with h | h
    · exact measure_eq_zero_iff_ae_notMem.1 h
    · exfalso
      have hS1 : ∀ᵐ x ∂μ, (P ^ (n + 1)) x = x := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx; simpa [S] using hx
      obtain ⟨e, he⟩ := exists_measurableEmbedding_real X
      let g : X → ℝ := fun x => (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun i => e ((P ^ i) x)
      have hg : Measurable g :=
        Finset.measurable_range_sup'' fun i _ => he.measurable.comp (hm i)
      have hgT : g ∘ T =ᵐ[μ] g := by
        filter_upwards [hS1] with x hx
        have e1 : ∀ i, (P ^ i) (T x) = (P ^ (i + 1)) x := fun i => by
          rw [pow_succ]; rfl
        simp only [g, comp_apply, e1]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i hi => ?_
          by_cases h' : i = n
          · subst h'
            rw [hx]
            exact Finset.le_sup' (fun i => e ((P ^ i) x)) (Finset.mem_range.2 (Nat.succ_pos i))
          · exact Finset.le_sup' (fun i => e ((P ^ i) x))
              (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
        · refine Finset.sup'_le _ _ fun i hi => ?_
          cases i with
          | zero =>
            have := Finset.le_sup' (fun i => e ((P ^ (i + 1)) x)) (Finset.self_mem_range_succ n)
            simpa only [hx, pow_zero, Equiv.Perm.one_apply] using this
          | succ i =>
            exact Finset.le_sup' (fun i => e ((P ^ (i + 1)) x))
              (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
      obtain ⟨v, hv⟩ := hT.quasiErgodic.ae_eq_const_of_ae_eq_comp_ae hg.aestronglyMeasurable hgT
      have hnull : μ (⋃ i : ℕ, (P ^ i) ⁻¹' (e ⁻¹' {v})) = 0 := by
        refine measure_iUnion_null fun i => ?_
        have hsub : (e ⁻¹' {v}).Subsingleton := fun a ha b hb =>
          he.injective ((ha : e a = v).trans (hb : e b = v).symm)
        have hmp : MeasurePreserving (P ^ i) μ μ := by
          simpa using mp_zpow hT.toMeasurePreserving (i : ℤ)
        rw [hmp.measure_preimage (he.measurable (measurableSet_singleton v)).nullMeasurableSet]
        exact hsub.measure_zero μ
      have : ∀ᵐ x ∂μ, False := by
        filter_upwards [hv, measure_eq_zero_iff_ae_notMem.1 hnull] with x h1 h2
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup'
          (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
          fun i => e ((P ^ i) x)
        exact h2 (mem_iUnion.2 ⟨i, hi.symm.trans h1⟩)
      simp at this
      exact IsProbabilityMeasure.ne_zero μ this
  rw [← ae_all_iff] at key
  filter_upwards [key] with x hx n hn
  rcases lt_trichotomy n 0 with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    refine absurd ?_ (hx m)
    have := congrArg (P ^ ((m : ℤ) + 1)) hn
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero] at this
    exact_mod_cast this.symm
  · exact h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    exact absurd (by exact_mod_cast hn) (hx m)

section greedy
variable {C : Type*} (idx : ℕ → C) (h g : ℕ → Equiv.Perm X) (E : C → Set X)

/-- The state: free origins, free targets and free edges. -/
def state : ℕ → Set X × Set X × (C → Set X)
  | 0 => (univ, univ, E)
  | n + 1 =>
    let S := state n
    let M := S.1 ∩ h n ⁻¹' (S.2.2 (idx n)) ∩ g n ⁻¹' S.2.1
    (S.1 \ M, S.2.1 \ (g n).symm ⁻¹' M, fun c => S.2.2 c \ {x | c = idx n ∧ (h n).symm x ∈ M})

/-- The origins matched at step `n`. -/
def paired (n : ℕ) : Set X :=
  (state idx h g E n).1 ∩ h n ⁻¹' ((state idx h g E n).2.2 (idx n)) ∩
    g n ⁻¹' (state idx h g E n).2.1

omit [MeasurableSpace X] in
lemma state_anti : Antitone (state idx h g E) :=
  antitone_nat_of_succ_le fun _ => ⟨sdiff_subset, sdiff_subset, fun _ => sdiff_subset⟩

variable {idx h g E}

omit [MeasurableSpace X] in
lemma paired_src {n m : ℕ} (hnm : n < m) {y : X} (hy : y ∈ paired idx h g E n) :
    y ∉ paired idx h g E m := fun h' =>
  ((state_anti idx h g E (Nat.succ_le_of_lt hnm)).1 h'.1.1).2 hy

omit [MeasurableSpace X] in
lemma paired_tgt {n m : ℕ} (hnm : n < m) {y y' : X} (hy : y ∈ paired idx h g E n)
    (hy' : y' ∈ paired idx h g E m) : g n y ≠ g m y' := fun e =>
  ((state_anti idx h g E (Nat.succ_le_of_lt hnm)).2.1 hy'.2).2 (by
    change (g n).symm (g m y') ∈ paired idx h g E n; rw [← e, Equiv.symm_apply_apply]; exact hy)

omit [MeasurableSpace X] in
lemma paired_edge {n m : ℕ} (hnm : n < m) {y y' : X} (hy : y ∈ paired idx h g E n)
    (hy' : y' ∈ paired idx h g E m) (hc : idx n = idx m) : h n y ≠ h m y' := fun e =>
  ((state_anti idx h g E (Nat.succ_le_of_lt hnm)).2.2 (idx m) hy'.1.2).2 ⟨hc.symm, by
    change (h n).symm (h m y') ∈ paired idx h g E n; rw [← e, Equiv.symm_apply_apply]; exact hy⟩

omit [MeasurableSpace X] in
lemma state_src_iff (n : ℕ) (y : X) :
    y ∈ (state idx h g E n).1 ↔ ∀ m < n, y ∉ paired idx h g E m := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change (y ∈ (state idx h g E n).1 ∧ y ∉ paired idx h g E n) ↔ _
    rw [ih, Nat.forall_lt_succ_right]

omit [MeasurableSpace X] in
lemma state_tgt_iff (n : ℕ) (y : X) :
    y ∈ (state idx h g E n).2.1 ↔ ∀ m < n, (g m).symm y ∉ paired idx h g E m := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change (y ∈ (state idx h g E n).2.1 ∧ (g n).symm y ∉ paired idx h g E n) ↔ _
    rw [ih, Nat.forall_lt_succ_right]

omit [MeasurableSpace X] in
lemma state_edge_iff (n : ℕ) (c : C) (y : X) :
    y ∈ (state idx h g E n).2.2 c ↔
      y ∈ E c ∧ ∀ m < n, c = idx m → (h m).symm y ∉ paired idx h g E m := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change (y ∈ (state idx h g E n).2.2 c ∧ ¬ (c = idx n ∧ (h n).symm y ∈ paired idx h g E n)) ↔ _
    rw [ih, Nat.forall_lt_succ_right, not_and, and_assoc]

variable (hh : ∀ n, MeasurePreserving (h n) μ μ) (hh' : ∀ n, MeasurePreserving (h n).symm μ μ)
  (hg : ∀ n, MeasurePreserving (g n) μ μ) (hg' : ∀ n, MeasurePreserving (g n).symm μ μ)
  (hE : ∀ c, MeasurableSet (E c))
include hh hh' hg hg' hE

lemma state_meas (n : ℕ) : MeasurableSet (state idx h g E n).1 ∧
    MeasurableSet (state idx h g E n).2.1 ∧ ∀ c, MeasurableSet ((state idx h g E n).2.2 c) := by
  induction n with
  | zero => exact ⟨.univ, .univ, hE⟩
  | succ n ih =>
    have hM : MeasurableSet (paired idx h g E n) :=
      (ih.1.inter ((hh n).measurable (ih.2.2 _))).inter ((hg n).measurable ih.2.1)
    exact ⟨ih.1.diff hM, ih.2.1.diff ((hg' n).measurable hM), fun c =>
      (ih.2.2 c).diff ((MeasurableSet.const _).inter ((hh' n).measurable hM))⟩

lemma paired_meas (n : ℕ) : MeasurableSet (paired idx h g E n) :=
  have ih := state_meas hh hh' hg hg' hE (idx := idx) n
  (ih.1.inter ((hh n).measurable (ih.2.2 _))).inter ((hg n).measurable ih.2.1)

/-- Almost every point is matched if the total measure of the edges is at least `1`. -/
lemma paired_exhaust [IsProbabilityMeasure μ] [Countable C] (h1 : 1 ≤ ∑' c, μ (E c))
    (hmeet : ∀ (A B : Set X) (c : C) (R : Set X), MeasurableSet A → MeasurableSet B →
      μ A ≠ 0 → μ B ≠ 0 → μ R ≠ 0 → ∃ n, idx n = c ∧ ∃ y ∈ A, h n y ∈ R ∧ g n y ∈ B) :
    μ (⋃ n, paired idx h g E n)ᶜ = 0 := by
  classical
  have hM := paired_meas hh hh' hg hg' hE (idx := idx)
  by_contra hF
  set F := (⋃ n, paired idx h g E n)ᶜ with hFdef
  set F' := (⋃ n, (g n).symm ⁻¹' paired idx h g E n)ᶜ with hF'def
  have hMU := MeasurableSet.iUnion hM
  have hMU' := MeasurableSet.iUnion fun n => (hg' n).measurable (hM n)
  have hdis : Pairwise (onFun Disjoint (paired idx h g E)) :=
    (pairwise_disjoint_on _).2 fun n m hnm => disjoint_left.2 fun y hy => paired_src hnm hy
  have hdis' : Pairwise (onFun Disjoint fun n => (g n).symm ⁻¹' paired idx h g E n) :=
    (pairwise_disjoint_on _).2 fun n m hnm => disjoint_left.2 fun y hy hy' =>
      paired_tgt hnm hy hy' (by simp)
  have e1 : μ (⋃ n, paired idx h g E n) = ∑' n, μ (paired idx h g E n) := measure_iUnion hdis hM
  have e2 : μ (⋃ n, (g n).symm ⁻¹' paired idx h g E n) = ∑' n, μ (paired idx h g E n) := by
    rw [measure_iUnion hdis' fun n => (hg' n).measurable (hM n)]
    exact tsum_congr fun n => (hg' n).measure_preimage (hM n).nullMeasurableSet
  have hF' : μ F' ≠ 0 := by
    rw [hF'def, measure_compl hMU' (measure_ne_top _ _), e2, ← e1,
      ← measure_compl hMU (measure_ne_top _ _)]
    exact hF
  let R : C → Set X := fun c => {x | x ∈ E c ∧ ∀ m, c = idx m → (h m).symm x ∉ paired idx h g E m}
  have hR : ∃ c, μ (R c) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ c, μ (E c) ≤ ∑' n, if c = idx n then μ (paired idx h g E n) else 0 := by
      intro c
      have hsub : E c ⊆ R c ∪ ⋃ n, {x | c = idx n ∧ (h n).symm x ∈ paired idx h g E n} := by
        intro x hx
        by_cases hx' : ∀ m, c = idx m → (h m).symm x ∉ paired idx h g E m
        · exact Or.inl ⟨hx, hx'⟩
        · push Not at hx'
          exact Or.inr (mem_iUnion.2 hx')
      calc μ (E c) ≤ μ (R c) + ∑' n, μ {x | c = idx n ∧ (h n).symm x ∈ paired idx h g E n} :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (by gcongr; exact measure_iUnion_le _))
        _ = _ := by
            rw [hcon c, zero_add]
            refine tsum_congr fun n => ?_
            split_ifs with hc
            · simp only [hc, true_and]
              exact (hh' n).measure_preimage (hM n).nullMeasurableSet
            · simp [hc]
    have h2 : (1 : ℝ≥0∞) ≤ μ (⋃ n, paired idx h g E n) := by
      calc (1 : ℝ≥0∞) ≤ _ := h1
        _ ≤ _ := tsum_le_tsum hle
        _ = ∑' n, μ (paired idx h g E n) := by
            rw [tsum_comm]
            exact tsum_congr fun n => tsum_ite_eq (idx n) _
        _ = _ := e1.symm
    exact hF ((prob_compl_eq_zero_iff hMU).2 (le_antisymm prob_le_one h2))
  obtain ⟨c, hc⟩ := hR
  obtain ⟨n, rfl, y, hy, hyR, hyB⟩ := hmeet F F' c (R c) hMU.compl hMU'.compl hF hF' hc
  refine hy (mem_iUnion.2 ⟨n, ⟨(state_src_iff n y).2 fun m _ hm => hy (mem_iUnion.2 ⟨m, hm⟩),
    (state_edge_iff n _ _).2 ⟨hyR.1, fun m _ => hyR.2 m⟩⟩, (state_tgt_iff n _).2 fun m _ hm =>
      hyB (mem_iUnion.2 ⟨m, hm⟩)⟩)

end greedy
end GaboriauLyons
