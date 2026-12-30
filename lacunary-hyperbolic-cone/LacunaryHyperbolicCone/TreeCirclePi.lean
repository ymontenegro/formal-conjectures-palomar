/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.Assembly

@[expose] public section

/-!
# Fundamental group of a tree times a circle

A real tree contracts along geodesics to a base point; continuity follows from the four-point
inequality. The rest is homotopy invariance and the fundamental group of the circle in Mathlib.
-/
noncomputable section
namespace LacunaryHyperbolic

open ConeModels Filter Topology
namespace TreeCirclePi

section Tree
variable {T : Type} [MetricSpace T] (hT : IsRealTree T) (o : T)

def geo (x : T) : ℝ → T := (hT.1 o x).choose
theorem geo_zero (x : T) : geo hT o x 0 = o := (hT.1 o x).choose_spec.1
theorem geo_end (x : T) : geo hT o x (dist o x) = x := (hT.1 o x).choose_spec.2.1
theorem geo_iso (x : T) {s t : ℝ} (hs : s ∈ Set.Icc 0 (dist o x)) (ht : t ∈ Set.Icc 0 (dist o x)) :
    dist (geo hT o x s) (geo hT o x t) = |s - t| := (hT.1 o x).choose_spec.2.2 s hs t ht

/-- Geodesics from `o` do not separate more than their endpoints. -/
theorem geo_near (x y : T) {s : ℝ} (h0 : 0 ≤ s) (hx : s ≤ dist o x) (hy : s ≤ dist o y) :
    dist (geo hT o x s) (geo hT o y s) ≤ dist x y := by
  set p := geo hT o x s
  set q := geo hT o y s
  have hpo : dist p o = s := by
    have := geo_iso hT o x ⟨h0, hx⟩ ⟨le_rfl, dist_nonneg⟩
    rwa [geo_zero, sub_zero, abs_of_nonneg h0] at this
  have hqo : dist q o = s := by
    have := geo_iso hT o y ⟨h0, hy⟩ ⟨le_rfl, dist_nonneg⟩
    rwa [geo_zero, sub_zero, abs_of_nonneg h0] at this
  have hpx : dist p x = dist o x - s := by
    have := geo_iso hT o x ⟨h0, hx⟩ ⟨dist_nonneg, le_rfl⟩
    rwa [geo_end, abs_sub_comm, abs_of_nonneg (by linarith)] at this
  have hqy : dist q y = dist o y - s := by
    have := geo_iso hT o y ⟨h0, hy⟩ ⟨dist_nonneg, le_rfl⟩
    rwa [geo_end, abs_sub_comm, abs_of_nonneg (by linarith)] at this
  have h1 := hT.2 p q o x
  have h2 := hT.2 q x o y
  have hd : 0 ≤ dist x y := dist_nonneg
  rw [hpo, hpx] at h1
  rw [hqo, hqy, dist_comm x o] at h2
  rw [hqo] at h1
  rcases le_max_iff.mp h1 with h | h <;> rcases le_max_iff.mp h2 with h' | h' <;> linarith

theorem geo_cont (x y : T) {s t : ℝ} (hs : s ∈ Set.Icc 0 (dist o x))
    (ht : t ∈ Set.Icc 0 (dist o y)) :
    dist (geo hT o x s) (geo hT o y t) ≤ |s - t| + dist x y := by
  rcases le_total s t with h | h
  · have h1 := geo_near hT o x y hs.1 hs.2 (h.trans ht.2)
    have h2 := geo_iso hT o y ⟨hs.1, h.trans ht.2⟩ ht
    have := dist_triangle (geo hT o x s) (geo hT o y s) (geo hT o y t)
    linarith
  · have h1 := geo_near hT o x y ht.1 (h.trans hs.2) ht.2
    have h2 := geo_iso hT o x hs ⟨ht.1, h.trans hs.2⟩
    have := dist_triangle (geo hT o x s) (geo hT o x t) (geo hT o y t)
    linarith

include hT o in
theorem contractible : ContractibleSpace T := by
  let a : unitInterval × T → ℝ := fun p ↦ (1 - (p.1 : ℝ)) * dist o p.2
  have ha : Continuous a := by fun_prop
  have hm : ∀ p, a p ∈ Set.Icc 0 (dist o p.2) := fun p ↦
    ⟨mul_nonneg (by linarith [p.1.2.2]) dist_nonneg,
      mul_le_of_le_one_left dist_nonneg (by linarith [p.1.2.1])⟩
  have hc : Continuous fun p : unitInterval × T ↦ geo hT o p.2 (a p) := by
    rw [continuous_iff_continuousAt]
    intro p
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun q ↦ geo_cont hT o q.2 p.2 (hm q) (hm p)) ?_
    have h : Continuous fun q : unitInterval × T ↦ |a q - a p| + dist q.2 p.2 := by fun_prop
    simpa using h.tendsto p
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨o, ⟨⟨⟨fun p ↦ geo hT o p.2 (a p), hc⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · simp [a, geo_end]
  · simp [a, geo_zero]

end Tree

theorem pi_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    ∃ y : Y, Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y y) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact ⟨(E.functor.obj ⟨x⟩).as, ⟨E.fullyFaithfulFunctor.mulEquivEnd _⟩⟩

theorem treeCirclePi1 : Assembly.TreeCirclePi1 := by
  intro X T _ _ hT f L hL hf x
  have : ContractibleSpace T := contractible hT (f x).1
  have h1 : LipschitzWith (Real.toNNReal L) f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.coe_toNNReal _ hL.le, Prod.dist_eq]
    refine le_trans ?_ (hf a b).1
    have h1 : 0 ≤ dist (f a).1 (f b).1 := dist_nonneg
    have h2 : 0 ≤ dist (f a).2 (f b).2 := dist_nonneg
    exact max_le (by linarith) (by linarith)
  have h2 : LipschitzWith (Real.toNNReal (2 * L)) f.symm := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.coe_toNNReal _ (by linarith)]
    have h := (hf (f.symm a) (f.symm b)).2
    simp only [Equiv.apply_symm_apply] at h
    have h3 : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h4 : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
    nlinarith
  let e : X ≃ₜ T × AddCircle (1 : ℝ) := ⟨f, h1.continuous, h2.continuous⟩
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit T
  let E : ContinuousMap.HomotopyEquiv X (AddCircle (1 : ℝ)) :=
    (e.toHomotopyEquiv.trans (u.prodCongr (.refl _))).trans
      (Homeomorph.punitProd _).toHomotopyEquiv
  obtain ⟨y, ⟨g⟩⟩ := pi_equiv E x
  exact ⟨g.trans (AddCircle.windingNumberIso (p := 1) y)⟩

end TreeCirclePi

end LacunaryHyperbolic
