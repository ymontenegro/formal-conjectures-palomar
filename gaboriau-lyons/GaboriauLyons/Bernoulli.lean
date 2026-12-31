/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Steps

@[expose] public section

/-!
# The Bernoulli action

It is essentially free and mixing. The labels of its vertices are independent, and events that
depend on finitely many levels of labels are dense.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal unitInterval symmDiff

namespace GaboriauLyons

variable {Γ : Type*} [Group Γ]

/-- The left action `shift` as a `MulAction`. -/
@[reducible] def shiftAct (Γ : Type*) [Group Γ] : MulAction Γ (Γ → I) where
  smul := shift
  one_smul x := by funext k; change x (1⁻¹ * k) = x k; simp
  mul_smul g h x := by
    funext k; change x ((g * h)⁻¹ * k) = x (h⁻¹ * (g⁻¹ * k)); rw [mul_inv_rev, mul_assoc]

attribute [local instance] shiftAct

theorem smul_eval (g : Γ) (x : Γ → I) (k : Γ) : (g • x) k = x (g⁻¹ * k) := rfl

instance : IsProbabilityMeasure (bernoulliMeasure Γ) := by unfold bernoulliMeasure; infer_instance

theorem shift_mp (g : Γ) : MeasurePreserving (g • · : (Γ → I) → Γ → I)
    (bernoulliMeasure Γ) (bernoulliMeasure Γ) := by
  refine ⟨measurable_pi_iff.2 fun k => measurable_pi_apply (g⁻¹ * k), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : Γ => (volume : Measure I)) (Equiv.mulLeft g)
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Γ => I) (Equiv.mulLeft g)) =
      (g • · : (Γ → I) → Γ → I) := by
    funext x k
    obtain ⟨m, rfl⟩ := (Equiv.mulLeft g).surjective k
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, smul_eval]
    simp
  rw [e] at h
  exact h

omit [Group Γ] in
theorem eval_mp (k : Γ) : MeasurePreserving (fun x : Γ → I => x k) (bernoulliMeasure Γ) volume :=
  measurePreserving_eval_infinitePi _ k

omit [Group Γ] in
theorem eval_indep : iIndepFun (fun (k : Γ) (x : Γ → I) => x k) (bernoulliMeasure Γ) :=
  iIndepFun_infinitePi (X := fun _ : Γ => (id : I → I)) fun _ => measurable_id

instance : NullSingletonClass (bernoulliMeasure Γ) := ⟨fun x => by
  refine measure_mono_null (t := (fun y : Γ → I => y 1) ⁻¹' {x 1}) (fun y hy => by
    rw [mem_singleton_iff.1 hy]; rfl) ?_
  rw [(eval_mp 1).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact measure_singleton _⟩

/-- The Bernoulli action of an infinite group is essentially free. -/
theorem shift_free [Countable Γ] :
    ∀ᵐ x ∂(bernoulliMeasure Γ), ∀ g : Γ, g • x = x → g = 1 := by
  refine ae_all_iff.2 fun g => ?_
  by_cases hg : g = 1
  · exact Filter.Eventually.of_forall fun _ _ => hg
  have hne : g⁻¹ ≠ 1 := by simpa using hg
  have hind := (eval_indep (Γ := Γ)).indepFun hne
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (eval_mp _).measurable.aemeasurable
    (eval_mp _).measurable.aemeasurable).1 hind
  rw [(eval_mp g⁻¹).map_eq, (eval_mp (1 : Γ)).map_eq] at hmap
  have mD : MeasurableSet {q : I × I | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
  have h0 : (volume : Measure I).prod volume {q : I × I | q.1 = q.2} = 0 := by
    rw [Measure.measure_prod_null mD]
    refine Filter.Eventually.of_forall fun a => ?_
    have : Prod.mk a ⁻¹' {q : I × I | q.1 = q.2} = {a} := by ext b; simp [eq_comm]
    change volume (Prod.mk a ⁻¹' {q : I × I | q.1 = q.2}) = 0
    rw [this]; exact measure_singleton a
  rw [← hmap, Measure.map_apply ((eval_mp _).measurable.prodMk (eval_mp _).measurable) mD] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hgx
  exact (hx (by have := congrFun hgx 1; rwa [smul_eval, mul_one] at this)).elim

/-! ### Mixing -/

/-- Events that depend on the coordinates in `K`. -/
@[reducible] def co (K : Set Γ) : MeasurableSpace (Γ → I) :=
  ⨆ k ∈ K, MeasurableSpace.comap (fun x : Γ → I => x k) inferInstance

omit [Group Γ] in
theorem co_eval {K : Set Γ} {k : Γ} (hk : k ∈ K) : Measurable[co K] fun x : Γ → I => x k :=
  (comap_measurable _).mono (le_iSup₂_of_le k hk le_rfl) le_rfl

omit [Group Γ] in
theorem co_indep {K L : Set Γ} (h : Disjoint K L) : Indep (co K) (co L) (bernoulliMeasure Γ) :=
  indep_iSup_of_disjoint (fun k => (measurable_pi_apply k).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 eval_indep) h

theorem shift_mixing {S T : Set (Γ → I)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS0 : bernoulliMeasure Γ S ≠ 0) (hT0 : bernoulliMeasure Γ T ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∃ F : Finset Γ, ∀ g ∉ F, c ≤ bernoulliMeasure Γ (S ∩ (g • ·) ⁻¹' T) := by
  classical
  set μ := bernoulliMeasure Γ
  have ha : 0 < μ.real S := ENNReal.toReal_pos hS0 (measure_ne_top _ _)
  have hb : 0 < μ.real T := ENNReal.toReal_pos hT0 (measure_ne_top _ _)
  have ha1 : μ.real S ≤ 1 := measureReal_le_one
  have hb1 : μ.real T ≤ 1 := measureReal_le_one
  set ε := μ.real S * μ.real T / 8 with hε
  have hε0 : 0 < ε := by positivity
  have approx : ∀ A : Set (Γ → I), MeasurableSet A →
      ∃ (s : Finset Γ) (A' : Set (Γ → I)), MeasurableSet[co (s : Set Γ)] A' ∧ MeasurableSet A' ∧
        μ.real (A' ∆ A) < ε := by
    intro A hA
    obtain ⟨A', hA', hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      isSetRing_measurableCylinders ⟨{univ}, countable_singleton _,
        singleton_subset_iff.2 (univ_mem_measurableCylinders (fun _ : Γ => I)), by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε0)
    obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders _).1 hA'
    refine ⟨s, _, ?_, hB.cylinder _, ?_⟩
    · have : Measurable[co (s : Set Γ)] (s.restrict (π := fun _ : Γ => I)) :=
        (@measurable_pi_iff _ _ _ (co (s : Set Γ)) _ _).2 fun k => co_eval k.2
      exact this hB
    · have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hd
      rwa [ENNReal.toReal_ofReal hε0.le] at this
  obtain ⟨s, S', cS, mS, dS⟩ := approx S hS
  obtain ⟨t, T', cT, mT, dT⟩ := approx T hT
  refine ⟨ENNReal.ofReal (μ.real S * μ.real T / 2), by simp [ha, hb],
    Finset.image₂ (fun j k => j * k⁻¹) t s, fun g hg => ?_⟩
  have cT' : MeasurableSet[co ((g⁻¹ * ·) '' (t : Set Γ))] ((g • · : (Γ → I) → Γ → I) ⁻¹' T') := by
    have h : @Measurable _ _ (co ((g⁻¹ * ·) '' (t : Set Γ))) (co (t : Set Γ))
        (g • · : (Γ → I) → Γ → I) := by
      refine measurable_iff_comap_le.2 ?_
      simp only [co, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      exact iSup₂_le fun k hk => (co_eval (mem_image_of_mem (g⁻¹ * ·) hk)).comap_le
    exact h cT
  have hdisj : Disjoint (s : Set Γ) ((g⁻¹ * ·) '' (t : Set Γ)) := by
    refine disjoint_left.2 ?_
    rintro _ hk ⟨j, hj, rfl⟩
    exact hg (Finset.mem_image₂.2 ⟨j, hj, _, hk, by simp⟩)
  have hprod : μ.real (S' ∩ (g • ·) ⁻¹' T') = μ.real S' * μ.real T' := by
    have h := (Indep_iff _ _ _).1 (co_indep hdisj) _ _ cS cT'
    rw [(shift_mp g).measure_preimage mT.nullMeasurableSet] at h
    simp only [Measure.real, μ, h, ENNReal.toReal_mul]
  have near : ∀ A A' : Set (Γ → I), μ.real (A' ∆ A) < ε → μ.real A - ε ≤ μ.real A' := by
    intro A A' h
    have : μ.real A ≤ μ.real A' + μ.real (A' ∆ A) := by
      refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
      by_cases hx' : x ∈ A'
      exacts [Or.inl hx', Or.inr (Or.inr ⟨hx, hx'⟩)]
    linarith
  have mg : μ.real ((g • ·) ⁻¹' (T' ∆ T)) = μ.real (T' ∆ T) := by
    simp only [Measure.real, μ,
      (shift_mp g).measure_preimage (mT.symmDiff hT).nullMeasurableSet]
  have hcov : μ.real (S' ∩ (g • ·) ⁻¹' T') ≤
      μ.real (S ∩ (g • ·) ⁻¹' T) + (μ.real (S' ∆ S) + μ.real (T' ∆ T)) := by
    rw [← mg]
    refine (measureReal_mono (s₂ := (S ∩ (g • ·) ⁻¹' T) ∪ (S' ∆ S ∪ (g • ·) ⁻¹' (T' ∆ T)))
      fun x hx => ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add_right (measureReal_union_le _ _) _))
    by_cases h1 : x ∈ S
    · by_cases h2 : g • x ∈ T
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx.2, h2⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hx.1, h1⟩))
  have n1 := near S S' dS
  have n2 := near T T' dT
  have hS'0 : 0 ≤ μ.real S' := measureReal_nonneg
  have hε1 : ε ≤ μ.real S := by rw [hε]; nlinarith
  have hε2 : ε ≤ μ.real T := by rw [hε]; nlinarith
  have hmul : (μ.real S - ε) * (μ.real T - ε) ≤ μ.real S' * μ.real T' :=
    mul_le_mul n1 n2 (by linarith) hS'0
  have : μ.real S * μ.real T / 2 ≤ μ.real (S ∩ (g • ·) ⁻¹' T) := by
    rw [hprod] at hcov
    nlinarith
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 this

/-! ### Labels -/

section Labels
variable {ι : Type*} {ℓ : ι → I → I}

/-- The label `q.2` at the vertex `q.1`. -/
def lab (ℓ : ι → I → I) (q : Γ × ι) (x : Γ → I) : I := ℓ q.2 (x q.1)

omit [Group Γ] in
theorem lab_meas (hm : ∀ i, Measurable (ℓ i)) (q : Γ × ι) : Measurable (lab ℓ q) :=
  (hm q.2).comp (measurable_pi_apply q.1)

omit [Group Γ] in
theorem lab_law (hm : ∀ i, Measurable (ℓ i)) (hl : ∀ i, (volume : Measure I).map (ℓ i) = volume)
    (q : Γ × ι) : (bernoulliMeasure Γ).map (lab ℓ q) = volume := by
  have : lab ℓ q = ℓ q.2 ∘ fun x : Γ → I => x q.1 := rfl
  rw [this, ← Measure.map_map (hm _) (eval_mp q.1).measurable, (eval_mp q.1).map_eq, hl]

omit [Group Γ] in
theorem lab_indep (hm : ∀ i, Measurable (ℓ i)) (hi : iIndepFun ℓ (volume : Measure I))
    (hl : ∀ i, (volume : Measure I).map (ℓ i) = volume) :
    iIndepFun (lab (Γ := Γ) ℓ) (bernoulliMeasure Γ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (lab_meas hm)]
  simp only [lab_law hm hl]
  have h1 : (volume : Measure I).map (fun t i => ℓ i t) = Measure.infinitePi fun _ => volume := by
    rw [hi.map_fun_eq_infinitePi_map hm]; simp only [hl]
  have m1 : Measurable fun (t : I) (i : ι) => ℓ i t := measurable_pi_iff.2 hm
  have h2 : (bernoulliMeasure Γ).map (fun x (k : Γ) (i : ι) => ℓ i (x k)) =
      Measure.infinitePi fun _ => Measure.infinitePi fun _ => volume := by
    rw [← h1]
    exact Measure.infinitePi_map_pi (fun _ : Γ => (volume : Measure I)) fun _ => m1
  have h3 := Measure.infinitePi_map_curry_symm (fun (_ : Γ) (_ : ι) => (volume : Measure I))
  have m2 : Measurable fun (x : Γ → I) (k : Γ) (i : ι) => ℓ i (x k) :=
    measurable_pi_iff.2 fun k => m1.comp (eval_mp (Γ := Γ) k).measurable
  rw [← h2, Measure.map_map (MeasurableEquiv.measurable _) m2] at h3
  exact h3

/-- Events that depend on the labels with index in `A`, at all vertices. -/
@[reducible] def sig (ℓ : ι → I → I) (A : Set ι) : MeasurableSpace (Γ → I) :=
  ⨆ q ∈ {q : Γ × ι | q.2 ∈ A}, MeasurableSpace.comap (lab ℓ q) inferInstance

omit [Group Γ] in
theorem sig_lab {A : Set ι} {q : Γ × ι} (hq : q.2 ∈ A) : Measurable[sig ℓ A] (lab ℓ q) :=
  (comap_measurable _).mono (le_iSup₂_of_le q hq le_rfl) le_rfl

omit [Group Γ] in
theorem sig_mono {A B : Set ι} (h : A ⊆ B) : sig (Γ := Γ) ℓ A ≤ sig ℓ B :=
  iSup₂_le fun _ hq => (sig_lab (h hq)).comap_le

omit [Group Γ] in
theorem sig_le (hm : ∀ i, Measurable (ℓ i)) (A : Set ι) :
    sig (Γ := Γ) ℓ A ≤ MeasurableSpace.pi :=
  iSup₂_le fun q _ => (lab_meas hm q).comap_le

theorem sig_inv (A : Set ι) (g : Γ) (s : Set (Γ → I)) (hs : MeasurableSet[sig ℓ A] s) :
    MeasurableSet[sig ℓ A] ((g • ·) ⁻¹' s) := by
  have h : @Measurable _ _ (sig ℓ A) (sig ℓ A) (g • · : (Γ → I) → Γ → I) := by
    refine measurable_iff_comap_le.2 ?_
    conv_lhs => rw [sig]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup₂_le fun q hq =>
      (sig_lab (ℓ := ℓ) (A := A) (q := (g⁻¹ * q.1, q.2)) hq).comap_le
  exact h hs

omit [Group Γ] in
theorem sig_indep (hm : ∀ i, Measurable (ℓ i)) (hi : iIndepFun ℓ (volume : Measure I))
    (hl : ∀ i, (volume : Measure I).map (ℓ i) = volume) {A B : Set ι} (h : Disjoint A B) :
    Indep (sig (Γ := Γ) ℓ A) (sig ℓ B) (bernoulliMeasure Γ) :=
  indep_iSup_of_disjoint (fun q => (lab_meas hm q).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 (lab_indep hm hi hl))
    (disjoint_left.2 fun _ h1 h2 => disjoint_left.1 h h1 h2)

omit [Group Γ] in
/-- Every measurable set agrees almost everywhere with one generated by the labels. -/
theorem sig_univ [Countable Γ] (hg : ∀ s : Set I, MeasurableSet s →
      ∃ t, MeasurableSet[⨆ i, MeasurableSpace.comap (ℓ i) inferInstance] t ∧ volume (s ∆ t) = 0)
    (hm : ∀ i, Measurable (ℓ i)) {s : Set (Γ → I)} (hs : MeasurableSet s) :
    ∃ t, MeasurableSet[sig ℓ univ] t ∧ bernoulliMeasure Γ (s ∆ t) = 0 := by
  have hle : (MeasurableSpace.pi : MeasurableSpace (Γ → I)) ≤
      @eventuallyMeasurableSpace _ (sig ℓ univ) (ae (bernoulliMeasure Γ)) _ := by
    refine iSup_le fun k => ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, h0⟩ := hg s hs
    have hle' : (⨆ i, MeasurableSpace.comap (ℓ i) inferInstance) ≤
        (inferInstance : MeasurableSpace I) := iSup_le fun i => (hm i).comap_le
    refine ⟨(fun x : Γ → I => x k) ⁻¹' t, ?_, ?_⟩
    · have h : @Measurable _ _ (sig (Γ := Γ) ℓ univ)
          (⨆ i, MeasurableSpace.comap (ℓ i) inferInstance) (fun x : Γ → I => x k) := by
        refine measurable_iff_comap_le.2 ?_
        simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        exact iSup_le fun i => (sig_lab (ℓ := ℓ) (A := univ) (q := (k, i)) (mem_univ _)).comap_le
      exact h ht
    · refine measure_symmDiff_eq_zero_iff.1 ?_
      have := (eval_mp k).measure_preimage (hs.symmDiff (hle' _ ht)).nullMeasurableSet
      rw [h0] at this
      exact this
  obtain ⟨t, ht, h⟩ := hle s hs
  exact ⟨t, ht, measure_symmDiff_eq_zero_iff.2 h⟩

omit [Group Γ] in
/-- Density of an increasing union of σ-algebras of labels. -/
theorem sig_dense [Countable Γ] (hg : ∀ s : Set I, MeasurableSet s →
      ∃ t, MeasurableSet[⨆ i, MeasurableSpace.comap (ℓ i) inferInstance] t ∧ volume (s ∆ t) = 0)
    (hm : ∀ i, Measurable (ℓ i)) {A : ℕ → Set ι} (hA : Monotone A) (hU : ⋃ n, A n = univ)
    {s : Set (Γ → I)} (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ n D, MeasurableSet[sig ℓ (A n)] D ∧ bernoulliMeasure Γ (s ∆ D) < ε := by
  obtain ⟨t, ht, h0⟩ := sig_univ hg hm hs
  let C : Set (Set (Γ → I)) := {D | ∃ n, MeasurableSet[sig ℓ (A n)] D}
  have hC : IsSetRing C := by
    have two : ∀ {D E}, D ∈ C → E ∈ C → ∃ n, MeasurableSet[sig ℓ (A n)] D ∧
        MeasurableSet[sig ℓ (A n)] E := by
      rintro D E ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨max n m, sig_mono (hA (le_max_left _ _)) _ hn, sig_mono (hA (le_max_right _ _)) _ hm⟩
    refine ⟨⟨0, @MeasurableSet.empty _ (sig ℓ (A 0))⟩, fun D E hD hE => ?_, fun D E hD hE => ?_⟩
    · obtain ⟨n, h1, h2⟩ := two hD hE; exact ⟨n, h1.union h2⟩
    · obtain ⟨n, h1, h2⟩ := two hD hE; exact ⟨n, h1.diff h2⟩
  have hgen : sig (Γ := Γ) ℓ univ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup₂_le fun q _ => ?_) (MeasurableSpace.generateFrom_le ?_)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ q.2 : q.2 ∈ ⋃ n, A n)
      rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨n, sig_lab hn hB⟩
    · rintro D ⟨n, hn⟩; exact sig_mono (subset_univ _) _ hn
  have hle := sig_le (Γ := Γ) hm univ
  obtain ⟨D, ⟨n, hn⟩, hd⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing _
    (sig ℓ univ) ((bernoulliMeasure Γ).trim hle) (isFiniteMeasure_trim hle) C hC
    ⟨{univ}, countable_singleton _, by
      rw [singleton_subset_iff]; exact ⟨0, @MeasurableSet.univ _ (sig ℓ (A 0))⟩, by simp⟩
    hgen t ht ε (pos_iff_ne_zero.2 hε)
  have mD : MeasurableSet[sig ℓ univ] D := sig_mono (subset_univ _) _ hn
  rw [trim_measurableSet_eq hle (@MeasurableSet.symmDiff _ (sig ℓ univ) _ _ mD ht)] at hd
  refine ⟨n, D, hn, lt_of_le_of_lt ?_ hd⟩
  calc _ ≤ bernoulliMeasure Γ (s ∆ t ∪ t ∆ D) := measure_mono (symmDiff_triangle _ _ _)
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [h0, zero_add, symmDiff_comm]

end Labels
end GaboriauLyons
