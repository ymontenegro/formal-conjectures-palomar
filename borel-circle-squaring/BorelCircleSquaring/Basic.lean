/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Discrepancy
public import BorelCircleSquaring.FiniteFlow
public import BorelCircleSquaring.Markers

/-!
# Definitions

Upper Minkowski dimension and Borel equidecomposability, stated as in `Challenge.lean`, followed by
the vocabulary shared by the modules: actions of `ℤᵈ`, flows and covers.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
namespace MarksUnger

/-- The upper Minkowski dimension `limsup_{δ → 0⁺} (k - log vol(S_δ) / log δ)`, where `S_δ` is the
open `δ`-thickening of `S`. -/
def upperMinkowskiDim {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k))) : EReal :=
  limsup (fun δ : ℝ => (k : EReal) - (volume (Metric.thickening δ S)).log / (Real.log δ : EReal))
    (𝓝[>] 0)

/-- `A` and `B` are equidecomposable by translations using finitely many Borel pieces. -/
def BorelEquidecomposable {k : ℕ} (A B : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin k))) (v : Fin m → EuclideanSpace ℝ (Fin k)),
    (∀ i, MeasurableSet (P i)) ∧
    Pairwise (Function.onFun Disjoint P) ∧ ⋃ i, P i = A ∧
    Pairwise (Function.onFun Disjoint fun i => (fun x => v i + x) '' P i) ∧
    ⋃ i, (fun x => v i + x) '' P i = B

/-- The empty set has dimension `⊥`. -/
theorem upperMinkowskiDim_empty {k : ℕ} : upperMinkowskiDim (∅ : Set (EuclideanSpace ℝ (Fin k))) =
    ⊥ := by
  unfold upperMinkowskiDim
  have : (fun δ : ℝ => (k : EReal) - (volume (Metric.thickening δ
      (∅ : Set (EuclideanSpace ℝ (Fin k))))).log / (Real.log δ : EReal)) =ᶠ[𝓝[>] 0] fun _ => ⊥ := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, h1] with δ h0 h1
    have : Real.log δ < 0 := Real.log_neg h0 h1
    simp [EReal.bot_div_of_neg_ne_bot (EReal.coe_neg'.mpr this) (EReal.coe_ne_bot _)]
  rw [limsup_congr this, limsup_const]

/-- Dimension `< k` gives a volume bound `δ^a` with `a > 0`, as used by the discrepancy lemma. -/
theorem exists_volume_bound {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))} (h : upperMinkowskiDim S <
    k) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      volume (Metric.thickening δ S) ≤ ENNReal.ofReal (δ ^ a) := by
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hck : c < k := by exact_mod_cast hc2
  refine ⟨k - c, by linarith, ?_⟩
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h1, eventually_lt_of_limsup_lt hc1] with δ h0 h1 h2
  have h0 : 0 < δ := h0
  have hl : Real.log δ < 0 := Real.log_neg h0 h1
  set V := volume (Metric.thickening δ S)
  rcases eq_or_ne V 0 with hV | hV
  · simp [hV]
  rcases eq_or_ne V ⊤ with hT | hT
  · rw [hT, ENNReal.log_top, EReal.top_div_of_neg_ne_bot (EReal.coe_neg'.mpr hl)
      (EReal.coe_ne_bot _)] at h2
    simp at h2
  have hVp : 0 < V.toReal := ENNReal.toReal_pos hV hT
  rw [ENNReal.log_pos_real hV hT] at h2
  have h3 : (k : ℝ) - Real.log V.toReal / Real.log δ < c := by
    have e : ((k : EReal) - ((Real.log V.toReal : ℝ) : EReal) / ((Real.log δ : ℝ) : EReal)) =
        (((k : ℝ) - Real.log V.toReal / Real.log δ : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.coe_div]; rfl
    rw [e] at h2
    exact EReal.coe_lt_coe_iff.mp h2
  have h4 : ((k : ℝ) - c) < Real.log V.toReal / Real.log δ := by linarith
  rw [lt_div_iff_of_neg hl] at h4
  rw [← ENNReal.ofReal_toReal hT]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_def_of_pos h0, ← Real.exp_log hVp]
  exact Real.exp_le_exp.mpr (by linarith)

/-! ## Actions of `ℤᵈ`, flows and covers -/

section Interface

/-- The action is free. -/
def IsFree (d : ℕ) (X : Type*) [AddAction (Fin d → ℤ) X] : Prop :=
  ∀ (g : Fin d → ℤ) (x : X), g +ᵥ x = x → g = 0

/-- Every shift is measurable. -/
def MeasurableAction (d : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin d → ℤ) X] : Prop :=
  ∀ g : Fin d → ℤ, Measurable fun x : X => g +ᵥ x

/-- There are maximal `r`-discrete Borel marker sets at every scale. -/
def HasMarkers (d : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin d → ℤ) X] : Prop :=
  ∀ r : ℕ, ∃ C : Set X, MeasurableSet C ∧ Discrete d r C ∧
    ∀ x, ∃ g : Fin d → ℤ, Near r g ∧ g +ᵥ x ∈ C

/-- The vectors of supremum norm at most 1, including 0. -/
def steps (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-1) 1

lemma mem_steps {d : ℕ} {g : Fin d → ℤ} : g ∈ steps d ↔ IsStep g := by
  simp [steps, IsStep, abs_le]

/-- `φ g x` is the flow along the edge `x → g +ᵥ x`; it is antisymmetric. -/
def Antisymm {d : ℕ} {X R : Type*} [AddAction (Fin d → ℤ) X] [Neg R]
    (φ : (Fin d → ℤ) → X → R) : Prop :=
  ∀ g x, φ g x = -φ (-g) (g +ᵥ x)

/-- The net flow out of `x`. -/
def divergence {d : ℕ} {X R : Type*} [AddCommMonoid R] (φ : (Fin d → ℤ) → X → R) (x : X) : R :=
  ∑ g ∈ steps d, φ g x

/-- The boundary vertices of `F`, inside and outside. -/
def BoundaryVertices {d : ℕ} (F : Finset (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {v | ∃ p, IsStep p ∧ ¬ (v ∈ F ↔ v + p ∈ F)}

/-- The Borel cover of Theorem 5.5. The region of index `(i, x)`, with `x ∈ C i`, is
`{v +ᵥ x | v ∈ F i x}`. Regions of distinct indices have boundaries at distance greater than `n`. -/
structure Cover (d : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin d → ℤ) X] (n : ℕ) where
  C : ℕ → Set X
  F : ℕ → X → Finset (Fin d → ℤ)
  medC : ∀ i, MeasurableSet (C i)
  medF : ∀ i S, MeasurableSet {x | F i x = S}
  covers : ∀ y, ∃ i, ∃ x ∈ C i, ∃ v ∈ F i x, v +ᵥ x = y
  connected : ∀ i, ∀ x ∈ C i, ((latticeGraph d).induce (F i x : Set (Fin d → ℤ))).Connected
  coconnected : ∀ i, ∀ x ∈ C i, ((latticeGraph d).induce (F i x : Set (Fin d → ℤ))ᶜ).Preconnected
  separated : ∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, ∀ v ∈ BoundaryVertices (F i x),
      ∀ w ∈ BoundaryVertices (F j y),
    ∀ g : Fin d → ℤ, Near n g → g +ᵥ (v +ᵥ x) = w +ᵥ y → i = j ∧ x = y

end Interface

/-! ## The action on the torus -/

/-- The action of `ℤᵈ` on the torus given by `u`: `n +ᵥ y = y + ∑ nᵢ uᵢ`. It is used with `letI`. -/
@[reducible] def torusAction {k d : ℕ} (u : Fin d → T k) : AddAction (Fin d → ℤ) (T k) where
  vadd n y := y + shift n u
  zero_vadd y := by change y + shift 0 u = y; simp [shift]
  add_vadd n m y := by
    change y + shift (n + m) u = y + shift m u + shift n u
    simp only [shift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel

end MarksUnger
