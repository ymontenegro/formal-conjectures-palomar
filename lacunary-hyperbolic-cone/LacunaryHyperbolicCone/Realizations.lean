/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.ConeSteps
public import LacunaryHyperbolicCone.TreeCirclePi
public import LacunaryHyperbolicCone.Statement

@[expose] public section

/-!
# From `ConeModel` to the final statement

The final statement quantifies over all realizations of the cone. This file shows that realizations
are uniquely isometric, so that the conclusion does not depend on the choice.
-/

noncomputable section
namespace LacunaryHyperbolic

open Filter Topology ConeModels

namespace Realizations

section Cone
variable {G : Type} [Group G] [MetricSpace G] {d : ℕ → ℝ} {ω : Ultrafilter ℕ}

/-- Two sequences have the same class exactly when their rescaled distance tends to 0. -/
theorem project_eq_iff (C : ConeModel G d ω) (a b : BoundedSeq G d ω) :
    C.project a = C.project b ↔
      Tendsto (fun n ↦ dist (a.val n) (b.val n) / d n) (ω : Filter ℕ) (𝓝 0) :=
  ⟨fun h ↦ by simpa [h] using C.distance_limit a b,
    fun h ↦ dist_eq_zero.1 (tendsto_nhds_unique (C.distance_limit a b) h)⟩

/-- Uniqueness: there is a unique isometry compatible with the projections. -/
theorem cone_unique (C D : ConeModel G d ω) :
    ∃! e : C.Carrier ≃ᵢ D.Carrier, ∀ a, e (C.project a) = D.project a := by
  have hd : ∀ a b, dist (C.project a) (C.project b) = dist (D.project a) (D.project b) :=
    fun a b ↦ tendsto_nhds_unique (C.distance_limit a b) (D.distance_limit a b)
  choose r hr using C.surjective
  have key : ∀ a, D.project (r (C.project a)) = D.project a := fun a ↦
    dist_eq_zero.1 (by rw [← hd, hr, dist_self])
  have iso : Isometry fun x ↦ D.project (r x) := Isometry.of_dist_eq fun x y ↦ by
    rw [← hd, hr, hr]
  refine ⟨⟨Equiv.ofBijective _ ⟨iso.injective, fun y ↦ ?_⟩, iso⟩, key, fun e he ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := D.surjective y
    exact ⟨C.project a, key a⟩
  · ext x
    obtain ⟨a, rfl⟩ := C.surjective x
    exact (he a).trans (key a).symm

/-- Boundedness for almost all `n` gives the same points as boundedness for all `n`, which is the
condition in the paper. -/
theorem bounded_everywhere (C : ConeModel G d ω) (x : C.Carrier) :
    ∃ a : BoundedSeq G d ω, C.project a = x ∧ ∃ K, ∀ n, dist (a.val n) 1 / d n ≤ K := by
  classical
  obtain ⟨a, rfl⟩ := C.surjective x
  obtain ⟨K, hK⟩ := a.property
  let b : ℕ → G := fun n ↦ if dist (a.val n) 1 / d n ≤ K then a.val n else 1
  have hb : ∀ n, dist (b n) 1 / d n ≤ max K 0 := fun n ↦ by
    by_cases h : dist (a.val n) 1 / d n ≤ K
    · simp only [b, ite_eq_left h]; exact h.trans (le_max_left _ _)
    · simp [b, ite_eq_right h]
  refine ⟨⟨b, _, .of_forall hb⟩, (project_eq_iff C _ _).2 ?_, _, hb⟩
  refine tendsto_const_nhds.congr' (hK.mono fun n hn ↦ ?_)
  simp [b, ite_eq_left hn]

/-- The conclusion does not depend on the chosen realization. -/
theorem conclusion_transfer (C D : ConeModel G d ω) (h : TreeCircleConclusion C) :
    TreeCircleConclusion D := by
  obtain ⟨e, -, -⟩ := cone_unique D C
  obtain ⟨⟨T, m, hT, hn, f, L, hL, hf⟩, -⟩ := h
  have hf' : ∀ x y : D.Carrier,
      dist ((e.toEquiv.trans f) x).1 ((e.toEquiv.trans f) y).1 +
        dist ((e.toEquiv.trans f) x).2 ((e.toEquiv.trans f) y).2 ≤ L * dist x y ∧
      dist x y ≤ L * (dist ((e.toEquiv.trans f) x).1 ((e.toEquiv.trans f) y).1 +
        dist ((e.toEquiv.trans f) x).2 ((e.toEquiv.trans f) y).2) := fun x y ↦ by
    have := hf (e x) (e y)
    rw [e.dist_eq] at this
    exact this
  exact ⟨⟨T, m, hT, hn, _, L, hL, hf'⟩, TreeCirclePi.treeCirclePi1 _ T hT _ L hL hf'⟩

end Cone

/-- The final statement follows from the main statement for `ConeModel`. -/
theorem statement_of (h : MainStatement) : LacunaryCone.Statement := by
  obtain ⟨G, g, P, d, h0, hm, ht, h⟩ := h
  let := P.normedGroup
  refine ⟨G, g, P, d, h0, hm, ht, fun ω hω ↦ ?_⟩
  obtain ⟨C, hC⟩ := h ω hω
  refine ⟨⟨@LacunaryCone.AsymptoticCone.mk G _ _ d ω C.Carrier C.metric C.project C.surjective
    C.distance_limit⟩, fun D ↦ ?_⟩
  exact conclusion_transfer C ⟨D.Carrier, D.metric, D.toCone, D.toCone_surjective, D.tendsto_dist⟩ hC

end Realizations

end LacunaryHyperbolic
