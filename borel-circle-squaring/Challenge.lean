/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Borel circle squaring

Marks and Unger (2017) proved that two bounded Borel sets in `ℝᵏ` of equal positive Lebesgue measure
whose boundaries have upper Minkowski dimension less than `k` are equidecomposable by translations
with finitely many Borel pieces. In particular, a disc and a square of equal area are.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace MarksUnger

/-- The upper Minkowski dimension `limsup_{δ → 0⁺} (k - log vol(S_δ) / log δ)`, where `S_δ` is the
open `δ`-thickening of `S`. The empty set has dimension `⊥`. -/
def upperMinkowskiDim {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k))) : EReal :=
  limsup (fun δ : ℝ => (k : EReal) - (volume (Metric.thickening δ S)).log / (Real.log δ : EReal))
    (𝓝[>] 0)

/-- `A` and `B` are equidecomposable by translations using finitely many Borel pieces: a finite
partition `P` of `A` into Borel sets and vectors `v i` such that the translates `v i + P i`
partition `B`. Empty pieces are allowed. -/
def BorelEquidecomposable {k : ℕ} (A B : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin k))) (v : Fin m → EuclideanSpace ℝ (Fin k)),
    (∀ i, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧ ⋃ i, P i = A ∧
      Pairwise (Function.onFun Disjoint fun i => (fun x => v i + x) '' P i) ∧
      ⋃ i, (fun x => v i + x) '' P i = B

/-- **Marks–Unger** (2017, Theorem 1.2). Let `k ≥ 1` and let `A, B ⊆ ℝᵏ` be bounded Borel sets of
equal positive Lebesgue measure whose boundaries have upper Minkowski dimension less than `k`. Then
`A` and `B` are equidecomposable by translations with finitely many Borel pieces. -/
theorem borel_equidecomposition {k : ℕ} (hk : 1 ≤ k) {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B)
    (hAB : volume A = volume B) (hpos : 0 < volume A)
    (dA : upperMinkowskiDim (frontier A) < k) (dB : upperMinkowskiDim (frontier B) < k) :
    BorelEquidecomposable A B := by
  sorry

/-- The closed square of side `s` with lower left corner `c`. -/
def square (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ i, y i ∈ Icc (c i) (c i + s)}

/-- **Borel circle squaring.** A closed disc and a closed square of equal area are equidecomposable
by translations with finitely many Borel pieces. -/
theorem borel_circle_squaring (x c : EuclideanSpace ℝ (Fin 2)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : s ^ 2 = Real.pi * r ^ 2) :
    BorelEquidecomposable (Metric.closedBall x r) (square c s) := by
  sorry

end MarksUnger
