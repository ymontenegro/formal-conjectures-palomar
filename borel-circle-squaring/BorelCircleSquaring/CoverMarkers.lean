/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.CoverGeometry

/-!
# Scales and markers of the cover

Borel shifts of the markers and the explicit scales of the cover, with ratio 24.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
namespace MarksUnger.CoverAux

/-- The scales of the cover: consecutive scales have ratio 24. -/
def scale (n i : ℕ) : ℕ := (n+1)*24^(i+1)

lemma scale_pos (n i : ℕ) : 0 < scale n i := by unfold scale; positivity

lemma scale_succ (n i : ℕ) : scale n (i+1) = 24 * scale n i := by
  simp [scale, pow_succ]; ring

lemma sum_scales (n i : ℕ) :
    23 * (∑ k ∈ Finset.range i, scale n k) + scale n 0 = scale n i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, scale_succ]; nlinarith

lemma scale_ge (n i : ℕ) : 24*(n+1) ≤ scale n i := by
  have := sum_scales n i
  have h0 : scale n 0 = 24*(n+1) := by simp [scale]; omega
  omega

lemma scale_div_four (n i : ℕ) : 4*(scale n i / 4) = scale n i := by
  have h : 4 ∣ scale n i := by
    refine ⟨(n+1)*6*24^i, ?_⟩
    simp [scale, pow_succ]; ring
  omega

lemma scale_bound (n i : ℕ) :
    2 * (scale n i / 4 + 3 * ∑ k ∈ Finset.range i, scale n k) ≤ scale n i := by
  have := scale_div_four n i
  have := sum_scales n i
  omega

lemma scale_collar (n i : ℕ) :
    24*(n+1) + 3 * (∑ k ∈ Finset.range i, scale n k) ≤ scale n i := by
  have h := sum_scales n i
  have h0 : scale n 0 = 24*(n+1) := by simp [scale]; omega
  omega

lemma scale_tendsto (n : ℕ) : Tendsto (scale n) atTop atTop := by
  apply tendsto_atTop_mono (f := fun i : ℕ => i)
  · intro i
    have hp : ∀ j : ℕ, j+1 ≤ 24^j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ]; omega
    have h : i+1 ≤ 24^(i+1) := (Nat.le_succ _).trans (hp (i+1))
    have h' : 24^(i+1) ≤ (n+1)*24^(i+1) := by nlinarith
    exact (Nat.le_succ i).trans (h.trans h')
  · exact tendsto_id

variable {d : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]

lemma measurable_shifted (hact : MeasurableAction d X) {f : X → (Fin d → ℤ)}
    (hf : Measurable f) : Measurable (fun x => f x +ᵥ x) := by
  have h : Measurable (fun p : (Fin d → ℤ) × X => p.1 +ᵥ p.2) :=
    measurable_from_prod_countable_right (fun g => hact g)
  exact h.comp (hf.prodMk measurable_id)

/-- Shifted markers: the required approximation holds at every point. -/
theorem exists_cover_markers (hact : MeasurableAction d X) (hm : HasMarkers d X) (n : ℕ) :
    ∃ C : ℕ → Set X, (∀ i, MeasurableSet (C i)) ∧
      (∀ i, Discrete d (4*scale n i) (C i)) ∧
      ∀ x, ∃ᶠ i in atTop, ∃ c ∈ C i, NearP (d := d) (scale n i / 4) x c := by
  choose C hC hd hc using fun i => hm (4*scale n i)
  have ht : Tendsto (fun i => 4*scale n i) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega) (scale_tendsto n)
  obtain ⟨f,hf,hi,ha⟩ := exists_approx_markers hact (fun i => by have := scale_pos n i; omega) ht hC
      hc
  let D : ℕ → Set X := fun i => {x | (-f i x) +ᵥ x ∈ C i}
  have inv : ∀ i x, f i ((-f i x) +ᵥ x) = f i x := fun i x => hi i _ x
  have commute : ∀ i (g : Fin d → ℤ) x,
      (-f i (g +ᵥ x)) +ᵥ (g +ᵥ x) = g +ᵥ ((-f i x) +ᵥ x) := by
    intro i g x
    rw [hi, vadd_vadd, vadd_vadd, add_comm]
  refine ⟨D, fun i => (measurable_shifted hact (hf i).neg) (hC i), ?_, ?_⟩
  · intro i x hx g hg hgx
    have h := hd i _ hx g hg (by simpa only [D, mem_ofPred_eq, commute] using hgx)
    have h' := congrArg (fun z => f i x +ᵥ z) h
    simpa [vadd_vadd, add_comm, add_left_comm, add_assoc] using h'
  · intro x
    refine (ha x 64 (by omega)).mono ?_
    rintro i ⟨h,hh,hbound⟩
    refine ⟨(h+f i x) +ᵥ x, ?_, h+f i x, ?_, rfl⟩
    · change (-f i ((h+f i x) +ᵥ x)) +ᵥ ((h+f i x) +ᵥ x) ∈ C i
      simpa [hi, vadd_vadd, add_comm, add_left_comm, add_assoc] using hh
    · intro j
      have hb := hbound j
      have hdiv := scale_div_four n i
      have hlarge := scale_ge n i
      change |h j + f i x j| ≤ (scale n i / 4 : ℕ)
      push_cast at hb
      have hc : (4:ℤ)*(scale n i / 4 : ℕ) = scale n i := by exact_mod_cast hdiv
      have hl : (24:ℤ) ≤ scale n i := by exact_mod_cast (by omega : 24 ≤ scale n i)
      omega

end MarksUnger.CoverAux
