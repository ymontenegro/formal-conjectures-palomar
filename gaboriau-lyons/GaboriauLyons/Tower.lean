/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.TowerErgodic

@[expose] public section

/-!
# The odometer of the tower

The tower gives an ergodic transformation whose orbits are joined by open edges of the stages.
-/

open MeasureTheory Set Filter
open scoped ENNReal symmDiff

namespace GaboriauLyons

section Odometer
variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [m0 : MeasurableSpace X] {μ : Measure X}
  {ℬ : ℕ → MeasurableSpace X} {O : ℕ → ℕ → Set X} {γ : ℕ → ℕ → Γ} {D Y : ℕ → Set X}
  {U : ℕ → (X → ℝ) → X → ℝ} {φ ψ : ℕ → X → X}

/-- Connection by open edges of the stages. -/
abbrev Connected (O : ℕ → ℕ → Set X) (γ : ℕ → ℕ → Γ) : X → X → Prop :=
  Relation.EqvGen fun y z => ∃ n j, y ∈ O n j ∧ z = γ n j • y

omit m0 in
theorem Connected.orbit {x y : X} (h : Connected O γ x y) : ∃ g : Γ, y = g • x := by
  induction h with
  | rel x y h => obtain ⟨n, j, _, h⟩ := h; exact ⟨_, h⟩
  | refl x => exact ⟨1, by simp⟩
  | symm x y _ ih => obtain ⟨g, rfl⟩ := ih; exact ⟨g⁻¹, by simp⟩
  | trans x y z _ _ h1 h2 =>
    obtain ⟨g, rfl⟩ := h1; obtain ⟨k, rfl⟩ := h2; exact ⟨k * g, by rw [mul_smul]⟩

/-- `comp φ k = φ 0 ∘ ⋯ ∘ φ (k - 1)`. -/
def comp (φ : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | k + 1 => comp φ k ∘ φ k

theorem TowerChain.anti (hc : TowerChain μ ℬ O γ D Y U φ ψ) : Antitone Y :=
  antitone_nat_of_succ_le fun n => (hc.isStep n).sub

theorem TowerChain.connected_φ (hc : TowerChain μ ℬ O γ D Y U φ ψ) (n : ℕ) (x : X) :
    Connected O γ x (φ n x) := by
  rcases (hc.isStep n).eφ x with h | ⟨j, h1, h2⟩
  · rw [h]; exact .refl _
  · exact .rel _ _ ⟨n, j, h1, h2⟩

theorem TowerChain.connected_ψ (hc : TowerChain μ ℬ O γ D Y U φ ψ) (n : ℕ) (x : X) :
    Connected O γ x (ψ n x) := by
  rcases (hc.isStep n).eψ x with h | ⟨j, h1, h2⟩
  · rw [h]; exact .refl _
  · exact .symm _ _ (.rel _ _ ⟨n, j, h1, h2⟩)

theorem TowerChain.connected_comp (hc : TowerChain μ ℬ O γ D Y U φ ψ) (n : ℕ) (x : X) :
    Connected O γ x (comp φ n x) := by
  induction n generalizing x with
  | zero => exact .refl _
  | succ n ih => exact (hc.connected_φ n x).trans _ _ _ (ih _)

theorem TowerChain.comp_meas (hc : TowerChain μ ℬ O γ D Y U φ ψ) (n : ℕ) :
    Measurable (comp φ n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact ih.comp (hc.isStep n).mφ0

theorem TowerChain.comp_inj (hc : TowerChain μ ℬ O γ D Y U φ ψ) (n : ℕ) :
    InjOn (comp φ n) (Y n) := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    intro x hx y hy hxy
    have h := ih ((hc.isStep n).maps x hx).1 ((hc.isStep n).maps y hy).1 hxy
    rw [← (hc.isStep n).left x hx, h, (hc.isStep n).left y hy]

theorem TowerChain.comp_lt (hc : TowerChain μ ℬ O γ D Y U φ ψ) {k l : ℕ} (h : k < l) :
    ∀ u ∈ Y l, ∃ v ∈ Y k \ Y (k + 1), comp φ l u = comp φ k v := by
  induction l, h using Nat.le_induction with
  | base => exact fun u hu => ⟨φ k u, (hc.isStep k).maps u hu, rfl⟩
  | succ l _ ih => exact fun u hu => ih (φ l u) ((hc.isStep l).maps u hu).1

theorem TowerChain.measure_Y [IsProbabilityMeasure μ] (hc : TowerChain μ ℬ O γ D Y U φ ψ) (n : ℕ) :
    μ (Y n) = (2⁻¹ : ℝ≥0∞) ^ n := by
  induction n with
  | zero => rw [hc.Y0]; simp
  | succ n ih => rw [(hc.isStep n).half, ih, pow_succ, ENNReal.div_eq_inv_mul, mul_comm]

/-- The odometer. Its inverse `S` is given by `S (φ k y) = φ 0 (⋯ φ (k-1) y)` for `y ∈ Y (k+1)`. -/
theorem TowerChain.exists_odometer [Countable Γ] [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hc : TowerChain μ ℬ O γ D Y U φ ψ) (hle : ∀ n, ℬ n ≤ m0)
    (hmp : ∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) :
    ∃ (S : X → X) (N : Set X), Measurable S ∧ (∀ x, Connected O γ x (S x)) ∧ MeasurableSet N ∧
      μ Nᶜ = 0 ∧ InjOn S N ∧ ∀ k, ∀ y ∈ Y (k + 1), S (φ k y) = comp φ k y := by
  classical
  let Z : ℕ → Set X := fun k => φ k '' Y (k + 1)
  have mZ : ∀ k, MeasurableSet (Z k) := fun k =>
    (image_measure hmp (hc.isStep k).mφ0 (fun x => (hc.connected_φ k x).orbit)
      (hle _ _ (hc.isStep k).mY') fun x hx y hy hxy => by
        rw [← (hc.isStep k).left x hx, hxy, (hc.isStep k).left y hy]).1
  have hZY : ∀ k, Z k ⊆ Y k \ Y (k + 1) := by
    rintro k _ ⟨y, hy, rfl⟩; exact (hc.isStep k).maps y hy
  have hZu : ∀ {k l x}, x ∈ Z k → x ∈ Z l → k = l := by
    intro k l x hk hl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hZY k hk).2 (hc.anti h (hZY l hl).1)
    · exact (hZY l hl).2 (hc.anti h (hZY k hk).1)
  have mN : MeasurableSet (⋃ k, Z k) := MeasurableSet.iUnion mZ
  let p : ℕ → X → Prop := fun k x => x ∈ Z k ∨ x ∉ ⋃ k, Z k
  have hp : ∀ x, ∃ k, p k x := fun x => by
    by_cases hx : x ∈ ⋃ k, Z k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx; exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr hx⟩
  let F : ℕ → X → X := fun k x => if x ∈ ⋃ k, Z k then comp φ k (ψ k x) else x
  let S : X → X := fun x => F (Nat.find (hp x)) x
  have hSZ : ∀ k, ∀ x ∈ Z k, S x = comp φ k (ψ k x) := by
    intro k x hx
    have hU : x ∈ ⋃ k, Z k := mem_iUnion.2 ⟨k, hx⟩
    have hf : Nat.find (hp x) = k := by
      rcases Nat.find_spec (hp x) with h | h
      exacts [hZu h hx, (h hU).elim]
    change F (Nat.find (hp x)) x = _
    rw [hf]
    simp only [F, hU, ite_true]
  have hSφ : ∀ k, ∀ y ∈ Y (k + 1), S (φ k y) = comp φ k y := fun k y hy => by
    rw [hSZ k _ ⟨y, hy, rfl⟩, (hc.isStep k).left y hy]
  refine ⟨S, ⋃ k, Z k, ?_, fun x => ?_, mN, ?_, ?_, hSφ⟩
  · refine Measurable.find (fun k => ?_) (fun k => ?_) hp
    · exact Measurable.ite mN ((hc.comp_meas k).comp (hc.isStep k).mψ0) measurable_id
    · exact (mZ k).union mN.compl
  · by_cases hx : x ∈ ⋃ k, Z k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      rw [hSZ k x hk]
      exact (hc.connected_ψ k x).trans _ _ _ (hc.connected_comp k _)
    · have : S x = x := by simp only [S, F, hx, ite_false]
      rw [this]; exact .refl _
  · have h0 : μ (⋂ n, Y n) = 0 := by
      refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := 2⁻¹) (by norm_num)) fun n => ?_) zero_le
      rw [← hc.measure_Y n]
      exact measure_mono (iInter_subset _ n)
    refine measure_mono_null (fun x hx => ?_)
      (measure_union_null h0 (measure_iUnion_null fun n => (hc.isStep n).defect))
    by_cases h : x ∈ ⋂ n, Y n
    · exact Or.inl h
    · right
      have h' : ∃ n, x ∉ Y n := by simpa using h
      obtain ⟨n, hn, hmin⟩ := Nat.findX h'
      cases n with
      | zero => rw [hc.Y0] at hn; exact (hn (mem_univ x)).elim
      | succ n =>
        have hxn : x ∈ Y n := not_not.1 (hmin n n.lt_succ_self)
        refine mem_iUnion.2 ⟨n, hxn, ?_⟩
        rintro (h1 | h1)
        exacts [hn h1, hx (mem_iUnion.2 ⟨n, h1⟩)]
  · intro x hx x' hx' hxx
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.1 hx'
    rw [hSφ k u hu, hSφ l v hv] at hxx
    have aux : ∀ {k l u v}, k < l → u ∈ Y (k + 1) → v ∈ Y (l + 1) →
        comp φ k u ≠ comp φ l v := by
      intro k l u v hkl hu hv he
      obtain ⟨w, hw, hw'⟩ := hc.comp_lt hkl v (hc.anti l.le_succ hv)
      rw [hw'] at he
      have := hc.comp_inj k (hc.anti k.le_succ hu) hw.1 he
      exact hw.2 (this ▸ hu)
    rcases lt_trichotomy k l with h | rfl | h
    · exact (aux h hu hv hxx).elim
    · rw [hc.comp_inj k (hc.anti k.le_succ hu) (hc.anti k.le_succ hv) hxx]
    · exact (aux h hv hu hxx.symm).elim

end Odometer

theorem tower : TowerStatement := by
  intro Γ X _ _ _ m0 _ μ _ hmp ℬ hmono hle hinv hf hdense O γ hst
  classical
  obtain ⟨f, hf, hf0⟩ := hf
  -- a dense countable family, each member in some `ℬ n`
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense (μ := μ)
  obtain ⟨a, ha⟩ := h𝒜c.exists_eq_range h𝒜.nonempty
  have ham : ∀ i, MeasurableSet (a i) := fun i => h𝒜.measurable _ (ha ▸ mem_range_self i)
  choose lv E hEm hEd using fun (q : ℕ × ℕ) => hdense (a q.1) (ham _)
    (ENNReal.ofReal (1 / ((q.2 : ℝ) + 1))) (by simpa using Nat.cast_add_one_pos q.2)
  -- a schedule that attends to each set infinitely often
  let D : ℕ → Set X := fun n =>
    let q := Nat.unpair (Nat.unpair n).1
    if lv q ≤ n then E q else ∅
  have hD : ∀ n, MeasurableSet[ℬ n] (D n) := fun n => by
    by_cases h : lv (Nat.unpair (Nat.unpair n).1) ≤ n
    · simp only [D, h, ite_true]; exact hmono h _ (hEm _)
    · simp only [D, h, ite_false]; exact @MeasurableSet.empty _ (ℬ n)
  have hDi : ∀ q N, ∃ n ≥ N, D n = E q := fun q N => by
    refine ⟨Nat.pair (Nat.pair q.1 q.2) (max N (lv q)),
      (le_max_left _ _).trans (Nat.right_le_pair _ _), ?_⟩
    have h : lv q ≤ Nat.pair (Nat.pair q.1 q.2) (max N (lv q)) :=
      (le_max_right _ _).trans (Nat.right_le_pair _ _)
    simp only [D, Nat.unpair_pair, Prod.mk.eta, h, ite_true]
  have hDd : ∀ s, MeasurableSet s → ∀ ε : ℝ, 0 < ε → ∃ E', MeasurableSet E' ∧
      (∀ N, ∃ n ≥ N, D n = E') ∧ μ.real (s ∆ E') < ε := by
    intro s hs ε hε
    obtain ⟨t, ht, hst⟩ := h𝒜.approx s hs (measure_ne_top _ _) (ε / 2) (by positivity)
    rw [ha] at ht
    obtain ⟨i, rfl⟩ := ht
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    refine ⟨E (i, k), hle _ _ (hEm _), hDi _, ?_⟩
    have h1 : μ.real (s ∆ a i) < ε / 2 := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hst
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have h2 : μ.real (a i ∆ E (i, k)) < 1 / ((k : ℝ) + 1) := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 (hEd (i, k))
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    calc _ ≤ μ.real (s ∆ a i ∪ a i ∆ E (i, k)) :=
          measureReal_mono (symmDiff_triangle s (a i) (E (i, k)))
      _ ≤ _ := measureReal_union_le _ _
      _ < ε := by linarith
  obtain ⟨Y, U, φ, ψ, hc⟩ := exists_towerChain (m0 := m0) hmp hmono hle hinv hf hf0 hst hD
  obtain ⟨S, N, mS, cS, mN, hN0, hSi, hSφ⟩ := hc.exists_odometer hle hmp
  obtain ⟨T, G, hT, mG, hG0, hGi, hGN, hTG, hTG'⟩ :=
    exists_equiv hmp mS (fun x => (cS x).orbit) mN hN0 hSi
  have cT : ∀ x, Connected O γ x (T x) := fun x => by
    by_cases hx : x ∈ G
    · rw [hTG x hx]; exact cS x
    · rw [hTG' x hx]; exact .refl _
  have hTs : MeasurePreserving T.symm μ μ := hT.symm
  refine ⟨T.symm, ⟨hTs, ?_⟩, fun x => ?_⟩
  · refine PreErgodic.of_preimage_eq_of_measurable T.symm.measurable hTs.quasiMeasurePreserving
      fun A mA hA => ?_
    have hAT : ∀ x, T x ∈ A ↔ x ∈ A := fun x => by
      have : T x ∈ T.symm ⁻¹' A ↔ T x ∈ A := by rw [hA]
      rw [← this]; simp
    have hGc : ∀ {x y}, Connected O γ x y → (y ∈ G ↔ x ∈ G) := fun h => by
      obtain ⟨g, rfl⟩ := h.orbit; exact hGi g _
    have hstep : ∀ n, ∀ y ∈ Y (n + 1), φ n y ∈ A ∩ G ↔ comp φ n y ∈ A ∩ G := by
      intro n y hy
      have g1 := hGc (hc.connected_φ n y)
      have g2 := hGc (hc.connected_comp n y)
      by_cases hG : y ∈ G
      · have h1 := hAT (φ n y)
        rw [hTG _ (g1.2 hG), hSφ n y hy] at h1
        simp only [mem_inter_iff, g1.2 hG, g2.2 hG, and_true, h1]
      · simp only [mem_inter_iff, mt g1.1 hG, mt g2.1 hG, and_false]
    have hcomp : ∀ n, ∀ y ∈ Y n, comp φ n y ∈ A ∩ G ↔ y ∈ A ∩ G := by
      intro n
      induction n with
      | zero => exact fun _ _ => Iff.rfl
      | succ n ih =>
        intro y hy
        exact (ih _ ((hc.isStep n).maps y hy).1).trans
          ((hstep n y hy).trans (ih y ((hc.isStep n).sub hy)))
    have hAG := hc.ergodic hle hmp hDd (mA.inter mG) fun n y hy =>
      ((hstep n y hy).trans (hcomp n y ((hc.isStep n).sub hy))).symm
    rw [eventuallyEmptyOrUniv_iff]
    have hGae : ∀ᵐ x ∂μ, x ∈ G := mem_ae_iff.2 hG0
    rcases hAG with h | h
    · right
      filter_upwards [hGae, measure_eq_zero_iff_ae_notMem.1 h] with x h1 h2 h3
      exact h2 ⟨h3, h1⟩
    · left
      have h' : ∀ᵐ x ∂μ, x ∈ A ∩ G := mem_ae_iff.2 h
      filter_upwards [h'] with x hx
      exact hx.1
  · have := cT (T.symm x)
    rw [T.apply_symm_apply] at this
    exact this.symm

end GaboriauLyons
