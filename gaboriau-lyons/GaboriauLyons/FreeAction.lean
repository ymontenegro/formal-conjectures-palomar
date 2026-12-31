/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.GreedyMatching

@[expose] public section

/-!
# From bridges to a free action

An ergodic transformation and bridges of total measure at least `1` give a free action of `F₂`.
-/

open MeasureTheory Set Function
open scoped ENNReal

namespace GaboriauLyons

lemma mp_perm_symm {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : Equiv.Perm X}
    (hp : MeasurePreserving p μ μ) (hm : Measurable p.symm) : MeasurePreserving p.symm μ μ :=
  MeasurePreserving.symm (⟨p, hp.measurable, hm⟩ : X ≃ᵐ X) hp

theorem freeAction : FreeActionStatement := by
  classical
  intro Γ X _ _ _ _ _ μ _ _ hmp T hT hTo C _ E γ hE h1 hbr
  have hC : Nonempty C := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    simp at h1
  set P : Equiv.Perm X := T.toEquiv with hP
  have hTm := hT.toMeasurePreserving
  obtain ⟨e, he⟩ := exists_surjective_nat (ℤ × C × ℤ)
  let idx : ℕ → C := fun n => (e n).2.1
  let h : ℕ → Equiv.Perm X := fun n => P ^ (e n).1
  let g : ℕ → Equiv.Perm X := fun n =>
    P ^ (e n).2.2 * MulAction.toPerm (γ (idx n)) * P ^ (e n).1
  have hh : ∀ n, MeasurePreserving (h n) μ μ := fun n => mp_zpow hTm _
  have hsymm : ∀ k : ℤ, (P ^ k).symm = P ^ (-k) := fun k => (zpow_neg P k).symm
  have hh' : ∀ n, MeasurePreserving (h n).symm μ μ := fun n => by
    simp only [h, hsymm]; exact mp_zpow hTm _
  have hg : ∀ n, MeasurePreserving (g n) μ μ := fun n =>
    ((mp_zpow hTm _).comp (hmp (γ (idx n)))).comp (mp_zpow hTm _)
  have hg' : ∀ n, MeasurePreserving (g n).symm μ μ := fun n => by
    refine mp_perm_symm (hg n) ?_
    have : ((g n).symm : X → X) = (P ^ (e n).1).symm ∘ ((γ (idx n))⁻¹ • ·) ∘
      (P ^ (e n).2.2).symm := rfl
    rw [this, hsymm, hsymm]
    exact (mp_zpow hTm _).measurable.comp ((hmp _).measurable.comp (mp_zpow hTm _).measurable)
  -- the hypotheses hold on a conull set invariant under `Γ`
  let Good : X → Prop := fun z => (∃ g : Γ, T z = g • z) ∧ (∃ g : Γ, T.symm z = g • z) ∧
    (∀ n : ℤ, (P ^ n) z = z → n = 0) ∧ ∀ c, z ∈ E c → ¬ Link T E γ c z z (γ c • z)
  have hGood : ∀ᵐ z ∂μ, Good z := by
    have hs : ∀ᵐ z ∂μ, ∃ g : Γ, T (T.symm z) = g • T.symm z :=
      (hTm.symm T).quasiMeasurePreserving.ae hTo
    filter_upwards [hTo, hs, ae_aperiodic hT, hbr] with z h1 h2 h3 h4
    refine ⟨h1, ?_, h3, h4⟩
    obtain ⟨g, hg⟩ := h2
    exact ⟨g⁻¹, by rw [eq_inv_smul_iff, ← hg, MeasurableEquiv.apply_symm_apply]⟩
  let Y : Set X := {z | ∀ g : Γ, Good (g • z)}
  have hY : ∀ᵐ z ∂μ, z ∈ Y := ae_all_iff.2 fun g => (hmp g).quasiMeasurePreserving.ae hGood
  have hYi : ∀ (g : Γ) z, z ∈ Y → g • z ∈ Y := fun g z hz k => by
    rw [← mul_smul]; exact hz _
  have hYg : ∀ z ∈ Y, Good z := fun z hz => by simpa using hz 1
  have hPo : ∀ k : ℤ, ∀ z ∈ Y, ∃ g : Γ, (P ^ k) z = g • z := by
    intro k
    induction k using Int.induction_on with
    | zero => exact fun z _ => ⟨1, by simp⟩
    | succ n ih =>
      intro z hz
      obtain ⟨g, hg⟩ := (hYg z hz).1
      obtain ⟨g', hg'⟩ := ih _ (hYi g z hz)
      refine ⟨g' * g, ?_⟩
      rw [zpow_add_one, Equiv.Perm.mul_apply, show P z = g • z from hg, hg', mul_smul]
    | pred n ih =>
      intro z hz
      obtain ⟨g, hg⟩ := (hYg z hz).2.1
      obtain ⟨g', hg'⟩ := ih _ (hYi g z hz)
      refine ⟨g' * g, ?_⟩
      rw [zpow_sub_one, Equiv.Perm.mul_apply, show P⁻¹ z = g • z from hg, hg', mul_smul]
  have hgo : ∀ n, ∀ z ∈ Y, ∃ k : Γ, g n z = k • z := by
    intro n z hz
    obtain ⟨a, ha⟩ := hPo (e n).1 z hz
    obtain ⟨b, hb⟩ := hPo (e n).2.2 _ (hYi (γ (idx n)) _ (hYi a z hz))
    exact ⟨b * (γ (idx n) * a), by
      change (P ^ (e n).2.2) (γ (idx n) • (P ^ (e n).1) z) = _
      rw [ha, hb, mul_smul, mul_smul]⟩
  -- matching
  let M : ℕ → Set X := paired idx h g E
  have hM : ∀ n, MeasurableSet (M n) := paired_meas hh hh' hg hg' hE
  have hex : μ (⋃ n, M n)ᶜ = 0 := by
    refine paired_exhaust hh hh' hg hg' hE h1 ?_
    intro A B c R hA hB hA0 hB0 hR0
    obtain ⟨x, hxR, ⟨k, hk⟩, k', hk'⟩ := ((frequently_ae_mem_iff.2 hR0).and_eventually
      ((ae_exists_zpow hT hA hA0).and
        ((hmp (γ c)).quasiMeasurePreserving.ae (ae_exists_zpow hT hB hB0)))).exists
    obtain ⟨n, hn⟩ := he (-k, c, k')
    have e1 : (P ^ (-k)) ((P ^ k) x) = x := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
    refine ⟨n, by simp [idx, hn], (P ^ k) x, hk, ?_, ?_⟩
    · simp only [h, hn]; rwa [e1]
    · change (P ^ (e n).2.2) (γ (e n).2.1 • (P ^ (e n).1) ((P ^ k) x)) ∈ B
      rw [hn]; simp only; rw [e1]; exact hk'
  have huniq : ∀ n m y, y ∈ M n → y ∈ M m → n = m := fun n m y hn hm => by
    rcases lt_trichotomy n m with hlt | heq | hlt
    · exact absurd hm (paired_src hlt hn)
    · exact heq
    · exact absurd hn (paired_src hlt hm)
  let num : X → ℕ := fun y => if hy : ∃ n, y ∈ M n then Nat.find hy else 0
  have hnum : ∀ n y, y ∈ M n → num y = n := fun n y hy => by
    have hy' : ∃ n, y ∈ M n := ⟨n, hy⟩
    simp only [num, dite_eq_left hy']
    exact huniq _ _ y (Nat.find_spec hy') hy
  have hnumm : Measurable num := by
    refine measurable_to_countable' fun n => ?_
    have : num ⁻¹' {n} = M n ∪ ((⋃ m, M m)ᶜ ∩ {_y | n = 0}) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
        mem_iUnion, mem_ofPred_eq]
      by_cases hy : ∃ m, y ∈ M m
      · obtain ⟨m, hm⟩ := hy
        rw [hnum m y hm]
        constructor
        · rintro rfl; exact Or.inl hm
        · rintro (h' | h')
          · exact huniq _ _ y hm h'
          · exact absurd ⟨m, hm⟩ h'.1
      · have hn : y ∉ M n := fun h' => hy ⟨n, h'⟩
        simp only [num, dite_eq_right hy, hn, false_or, hy, not_false_eq_true, true_and]
        exact eq_comm
    rw [this]
    exact (hM n).union ((MeasurableSet.iUnion hM).compl.inter (.const _))
  let f : X → X := fun y => g (num y) y
  have hf : Measurable f := by
    have h2 : Measurable fun q : X × ℕ => g q.2 q.1 :=
      measurable_from_prod_countable_left fun n => (hg n).measurable
    exact h2.comp (measurable_id.prodMk hnumm)
  let S : Set X := {y | ∃ k : Γ, f y = k • y}
  have hS : MeasurableSet S := by
    have : S = ⋃ k : Γ, {y | f y = k • y} := by ext; simp [S]
    rw [this]
    exact .iUnion fun k => measurableSet_eq_fun hf (hmp k).measurable
  let f₁ : X → X := fun y => if y ∈ S then f y else y
  have hf₁ : Measurable f₁ := Measurable.ite hS hf measurable_id
  have hf₁o : ∀ y, ∃ k : Γ, f₁ y = k • y := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨k, hk⟩ := id hy; exact ⟨k, by simp only [f₁, ite_eq_left hy, hk]⟩
    · exact ⟨1, by simp only [f₁, ite_eq_right hy, one_smul]⟩
  have hN : MeasurableSet ((⋃ n, M n) ∩ S) := (MeasurableSet.iUnion hM).inter hS
  have hN0 : μ ((⋃ n, M n) ∩ S)ᶜ = 0 := by
    rw [compl_inter]
    refine measure_union_null hex (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hY] with y hy
    exact not_not.2 (hgo _ y hy)
  have hinj : InjOn f₁ ((⋃ n, M n) ∩ S) := by
    rintro y ⟨hy, hyS⟩ y' ⟨hy', hyS'⟩ heq
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy'
    simp only [f₁, ite_eq_left hyS, ite_eq_left hyS', f, hnum n y hn, hnum m y' hm] at heq
    rcases lt_trichotomy n m with hlt | rfl | hlt
    · exact absurd heq (paired_tgt hlt hn hm)
    · exact (g n).injective heq
    · exact absurd heq.symm (paired_tgt hlt hm hn)
  obtain ⟨V, G, hVm, -, hG0, hGi, hGN, hVf, hVid⟩ := exists_equiv hmp hf₁ hf₁o hN hN0 hinj
  have hVo : ∀ z, ∃ k : Γ, V z = k • z := fun z => by
    by_cases hz : z ∈ G
    · rw [hVf z hz]; exact hf₁o z
    · exact ⟨1, by rw [hVid z hz, one_smul]⟩
  let X₀ : Set X := G ∩ Y
  have hX₀ : ∀ᵐ z ∂μ, z ∈ X₀ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hG0, hY] with z h1 h2
    exact ⟨not_not.1 h1, h2⟩
  have hX₀i : ∀ (k : Γ) z, z ∈ X₀ → k • z ∈ X₀ := fun k z hz => ⟨(hGi k z).2 hz.1, hYi k z hz.2⟩
  let a : X → C × X := fun y => (idx (num y), h (num y) y)
  have hVX : ∀ y ∈ X₀, ∃ n, y ∈ M n ∧ V y = g n y ∧ a y = (idx n, h n y) := by
    intro y hy
    obtain ⟨h2, hyS⟩ := hGN hy.1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h2
    refine ⟨n, hn, ?_, by simp only [a, hnum n y hn]⟩
    rw [hVf y hy.1]
    simp only [f₁, ite_eq_left hyS, f, hnum n y hn]
  have hsymmo : ∀ z, ∃ k : Γ, V.symm z = k • z := fun z => by
    obtain ⟨k, hk⟩ := hVo (V.symm z)
    exact ⟨k⁻¹, by rw [eq_inv_smul_iff, ← hk, MeasurableEquiv.apply_symm_apply]⟩
  have hfree : ∀ y ∈ X₀, ∀ w : FreeGroup (Fin 2),
      FreeGroup.lift (gen T V.toEquiv) w y = y → w = 1 := by
    intro y hy w hw
    refine word_eq_one_of_bridges (E := E) (γ := γ) T V.toEquiv a
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy w hw
    · intro z hz; obtain ⟨k, hk⟩ := (hYg z hz.2).1; rw [hk]; exact hX₀i k z hz
    · intro z hz; obtain ⟨k, hk⟩ := (hYg z hz.2).2.1; rw [hk]; exact hX₀i k z hz
    · intro z hz; obtain ⟨k, hk⟩ := hVo z
      change V z ∈ X₀; rw [hk]; exact hX₀i k z hz
    · intro z hz; obtain ⟨k, hk⟩ := hsymmo z
      change V.symm z ∈ X₀; rw [hk]; exact hX₀i k z hz
    · exact fun z hz => (hYg z hz.2).2.2.1
    · intro z hz z' hz' heq
      obtain ⟨n, hn, -, h2⟩ := hVX z hz
      obtain ⟨m, hm, -, h2'⟩ := hVX z' hz'
      rw [h2, h2'] at heq
      obtain ⟨hc, hx⟩ := Prod.mk.inj heq
      rcases lt_trichotomy n m with hlt | rfl | hlt
      · exact absurd hx (paired_edge hlt hn hm hc)
      · exact (h n).injective hx
      · exact absurd hx.symm (paired_edge hlt hm hn hc.symm)
    · intro z hz
      obtain ⟨n, hn, -, h2⟩ := hVX z hz
      rw [h2]
      exact ((state_edge_iff n _ _).1 hn.1.2).1
    · intro z hz
      obtain ⟨n, -, -, h2⟩ := hVX z hz
      exact ⟨(e n).1, by rw [h2]⟩
    · intro z hz
      obtain ⟨n, -, h3, h2⟩ := hVX z hz
      refine ⟨-(e n).2.2, ?_⟩
      rw [h2]
      change _ = (P ^ (-(e n).2.2)) (V z)
      rw [h3]
      change _ = (P ^ (-(e n).2.2)) ((P ^ (e n).2.2) (γ (idx n) • (P ^ (e n).1) z))
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
    · intro z hz
      obtain ⟨n, hn, -, h2⟩ := hVX z hz
      have hzE : (a z).2 ∈ E (a z).1 := by
        rw [h2]; exact ((state_edge_iff n _ _).1 hn.1.2).1
      have hzY : (a z).2 ∈ Y := by
        obtain ⟨k, hk⟩ := hPo (e n).1 z hz.2
        have : (a z).2 = k • z := by rw [h2]; exact hk
        rw [this]; exact hYi k z hz.2
      exact (hYg _ hzY).2.2.2 _ hzE
  have hev : ∀ L, (FreeGroup.lift (gen T V.toEquiv) (FreeGroup.mk L) : X → X) =
      ev T V.toEquiv L := fun L => funext fun y => ev_eq T V.toEquiv L y
  refine ⟨FreeGroup.lift (gen T V.toEquiv), ⟨?_, ?_, ?_⟩, by simp [gen, hP], ?_⟩
  · intro w
    rw [← FreeGroup.mk_toWord (x := w), hev]
    induction w.toWord with
    | nil => exact MeasurePreserving.id μ
    | cons l L ih =>
      refine MeasurePreserving.comp (g := (if l.2 then gen T V.toEquiv l.1 else
        (gen T V.toEquiv l.1)⁻¹ : Equiv.Perm X)) ?_ ih
      obtain ⟨i, ε⟩ := l
      fin_cases i <;> cases ε
      · exact hTm.symm T
      · exact hTm
      · exact hVm.symm V
      · exact hVm
  · filter_upwards [hX₀] with y hy w hw using hfree y hy w hw
  · intro s hs hinv
    have h0 := hinv (.of 0)
    have h2 : T ⁻¹' s = s := by
      have : (FreeGroup.lift (gen T V.toEquiv) (.of 0) : X → X) = T := by
        rw [FreeGroup.lift_apply_of]; rfl
      rwa [this] at h0
    exact hT.toPreErgodic.measure_self_or_compl_eq_zero hs.nullMeasurableSet (by rw [h2])
  · filter_upwards [hX₀] with y hy w
    rw [← FreeGroup.mk_toWord (x := w), hev]
    suffices hh : ∃ k : Γ, ev T V.toEquiv w.toWord y = k • y from hh
    induction w.toWord with
    | nil => exact ⟨1, by simp [ev]⟩
    | cons l L ih =>
      obtain ⟨k, hk⟩ := ih
      have hz : k • y ∈ X₀ := hX₀i k y hy
      have : ∃ k' : Γ, ev T V.toEquiv (l :: L) y = k' • (k • y) := by
        obtain ⟨i, ε⟩ := l
        simp only [ev, hk]
        fin_cases i <;> cases ε
        · exact (hYg _ hz.2).2.1
        · exact (hYg _ hz.2).1
        · exact hsymmo _
        · exact hVo _
      obtain ⟨k', hk'⟩ := this
      exact ⟨k' * k, by rw [hk', mul_smul]⟩

end GaboriauLyons
