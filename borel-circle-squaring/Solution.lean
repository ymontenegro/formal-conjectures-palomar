/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Torus

/-!
# Borel circle squaring

The theorem of Marks and Unger on Borel equidecompositions by translations, and Borel circle
squaring as a corollary. The compared statements are those of `Challenge.lean`. The case
of convex sets, `convex_equidecomposition`, is an intermediate result and is not in the challenge.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
namespace MarksUnger

/-- **Marks–Unger.** Let `k ≥ 1` and let `A, B ⊆ ℝᵏ` be bounded Borel sets of equal positive
Lebesgue measure whose boundaries have upper Minkowski dimension less than `k`. Then `A` and `B`
are equidecomposable by translations with finitely many Borel pieces. -/
theorem borel_equidecomposition {k : ℕ} (hk : 1 ≤ k) {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B)
    (hAB : volume A = volume B) (hpos : 0 < volume A)
    (dA : upperMinkowskiDim (frontier A) < k) (dB : upperMinkowskiDim (frontier B) < k) :
    BorelEquidecomposable A B := by
  obtain ⟨A', B', a, C₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    transference hk hA hB bA bB hAB hpos dA dB
  obtain ⟨S, τ, t1, t2, t3⟩ := torus_equidecomposition hk h1 h2 h3 h4 h5 h6 h7
  exact h8 S τ t1 t2 t3

/-- Two bounded convex sets with interior and equal volume are equidecomposable by translations
with finitely many Borel pieces. -/
theorem convex_equidecomposition {k : ℕ} (hk : 1 ≤ k) {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (cA : Convex ℝ A) (cB : Convex ℝ B)
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B)
    (iA : (interior A).Nonempty) (iB : (interior B).Nonempty) (hAB : volume A = volume B) :
    BorelEquidecomposable A B :=
  borel_equidecomposition hk hA hB bA bB hAB
    ((isOpen_interior.measure_pos _ iA).trans_le (measure_mono interior_subset))
    (upperMinkowskiDim_convex cA bA iA) (upperMinkowskiDim_convex cB bB iB)

/-- **Borel circle squaring.** A closed disc and a closed square of equal area are equidecomposable
by translations with finitely many Borel pieces. -/
theorem borel_circle_squaring (x c : EuclideanSpace ℝ (Fin 2)) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (h : s ^ 2 = Real.pi * r ^ 2) :
    BorelEquidecomposable (Metric.closedBall x r) (square c s) := by
  have coord : ∀ i : Fin 2, Continuous fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have eQ : square c s = ⋂ i, (fun y : EuclideanSpace ℝ (Fin 2) => y i) ⁻¹'
      Icc (c i) (c i + s) := by ext y; simp [square]
  have hQ : IsClosed (square c s) := by
    rw [eQ]; exact isClosed_iInter fun i => isClosed_Icc.preimage (coord i)
  have cQ : Convex ℝ (square c s) := by
    intro y hy z hz a b ha hb hab i
    exact (convex_Icc (c i) (c i + s)) (hy i) (hz i) ha hb hab
  have bQ : Bornology.IsBounded (square c s) := by
    refine (Metric.isBounded_closedBall (x := c) (r := (2 : ℕ) * s)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine norm_le_of_coord hs.le fun i => ?_
    have := hy i
    simp only [PiLp.sub_apply]; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have iQ : (interior (square c s)).Nonempty := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ i, (fun y : EuclideanSpace ℝ (Fin 2) => y i) ⁻¹'
      Ioo (c i) (c i + s)
    have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (coord i)
    refine ⟨WithLp.toLp 2 fun i => c i + s / 2, interior_maximal ?_ hU ?_⟩
    · rw [eQ]; exact iInter_mono fun i => preimage_mono Ioo_subset_Icc_self
    · refine mem_iInter.mpr fun i => ?_
      change c i + s / 2 ∈ Ioo (c i) (c i + s)
      constructor <;> linarith
  have vQ : volume (square c s) = ENNReal.ofReal (s ^ 2) := by
    have h1 : volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' square c s) =
        volume (square c s) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
          (Fin 2)).symm.measure_preimage_equiv _
    have h2 : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' square c s =
        univ.pi fun i => Icc (c i) (c i + s) := by
      ext y; simp only [mem_univ_pi]; rfl
    rw [← h1, h2, volume_pi_pi]
    simp [Real.volume_Icc, sq, ENNReal.ofReal_mul hs.le]
  refine convex_equidecomposition (by norm_num) Metric.isClosed_closedBall.measurableSet
      hQ.measurableSet
    (convex_closedBall x r) cQ Metric.isBounded_closedBall bQ ?_ iQ ?_
  · exact ⟨x, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩
  · rw [vQ, h, EuclideanSpace.volume_closedBall_fin_two, mul_comm Real.pi,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le]

end MarksUnger
