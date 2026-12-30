/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Asymptotic cones: ultralimit, completeness, geodesics and the four-point condition

`Cone.Bounded` agrees by definition with `ConeModels.BoundedSeq`, so `Cone.ConeSpace` directly gives
a `ConeModels.ConeModel`.
-/

noncomputable section
namespace LacunaryHyperbolic

open Filter Topology

namespace Cone

variable {ω : Ultrafilter ℕ}

/-- A positive scale. This is enough for the existence of the cone; completeness and geodesics also
require that it tends to infinity along `ω`. -/
structure Scale (ω : Ultrafilter ℕ) where
  val : ℕ → ℝ
  pos : ∀ n, 0 < val n

/-- Sequences at distance `O(dₙ)` from the identity. -/
def Bounded (G : Type*) [PseudoMetricSpace G] [One G] (s : Scale ω) :=
  {a : ℕ → G // ∃ C : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (a n) 1 / s.val n ≤ C}

/-- A bounded real sequence converges along an ultrafilter. -/
theorem exists_lim {f : ℕ → ℝ} {C : ℝ} (h0 : ∀ n, 0 ≤ f n)
    (hC : ∀ᶠ n in (ω : Filter ℕ), f n ≤ C) : ∃ L, Tendsto f (ω : Filter ℕ) (𝓝 L) := by
  obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds (ω.map f)
    (by
      rw [le_principal_iff]
      exact hC.mono fun n hn ↦ ⟨h0 n, hn⟩)
  exact ⟨L, hL⟩

section Metric
variable {G : Type*} [PseudoMetricSpace G] [One G] {s : Scale ω}

theorem exists_dist (a b : Bounded G s) :
    ∃ L, Tendsto (fun n ↦ dist (a.1 n) (b.1 n) / s.val n) (ω : Filter ℕ) (𝓝 L) := by
  obtain ⟨C, hC⟩ := a.2
  obtain ⟨C', hC'⟩ := b.2
  refine exists_lim (C := C + C') (fun n ↦ div_nonneg dist_nonneg (s.pos n).le) ?_
  filter_upwards [hC, hC'] with n h h'
  calc _ ≤ (dist (a.1 n) 1 + dist (b.1 n) 1) / s.val n :=
        div_le_div_of_nonneg_right (dist_triangle_right _ _ _) (s.pos n).le
    _ ≤ _ := by rw [add_div]; exact add_le_add h h'

instance : PseudoMetricSpace (Bounded G s) where
  dist a b := Classical.choose (exists_dist a b)
  dist_self a := tendsto_nhds_unique (Classical.choose_spec (exists_dist a a)) (by simp)
  dist_comm a b := tendsto_nhds_unique (Classical.choose_spec (exists_dist a b))
    (by simpa only [dist_comm] using Classical.choose_spec (exists_dist b a))
  dist_triangle a b c := le_of_tendsto_of_tendsto' (Classical.choose_spec (exists_dist a c))
    ((Classical.choose_spec (exists_dist a b)).add (Classical.choose_spec (exists_dist b c)))
    fun n ↦ by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (s.pos n).le

/-- The distance is the ultralimit of the rescaled distances. -/
theorem tendsto_dist (a b : Bounded G s) :
    Tendsto (fun n ↦ dist (a.1 n) (b.1 n) / s.val n) (ω : Filter ℕ) (𝓝 (dist a b)) :=
  Classical.choose_spec (exists_dist a b)

variable (G s) in
/-- The asymptotic cone. -/
abbrev ConeSpace := SeparationQuotient (Bounded G s)

/-- The class of a bounded sequence. -/
abbrev cl (a : Bounded G s) : ConeSpace G s := SeparationQuotient.mk a

theorem cl_surjective : Function.Surjective (cl : Bounded G s → ConeSpace G s) :=
  SeparationQuotient.surjective_mk

theorem tendsto_cl (a b : Bounded G s) :
    Tendsto (fun n ↦ dist (a.1 n) (b.1 n) / s.val n) (ω : Filter ℕ) (𝓝 (dist (cl a) (cl b))) := by
  rw [SeparationQuotient.dist_mk]; exact tendsto_dist a b

theorem dist_cl_eq {a b : Bounded G s} {L : ℝ}
    (h : Tendsto (fun n ↦ dist (a.1 n) (b.1 n) / s.val n) (ω : Filter ℕ) (𝓝 L)) :
    dist (cl a) (cl b) = L := tendsto_nhds_unique (tendsto_cl a b) h

theorem cl_eq {a b : Bounded G s}
    (h : Tendsto (fun n ↦ dist (a.1 n) (b.1 n) / s.val n) (ω : Filter ℕ) (𝓝 0)) :
    cl a = cl b := dist_eq_zero.1 (dist_cl_eq h)

/-- A sequence at distance `O(dₙ)` from a bounded one is bounded. -/
theorem bounded_of {x : ℕ → G} (a : Bounded G s) {C : ℝ}
    (h : ∀ᶠ n in (ω : Filter ℕ), dist (x n) (a.1 n) / s.val n ≤ C) :
    ∃ C : ℝ, ∀ᶠ n in (ω : Filter ℕ), dist (x n) 1 / s.val n ≤ C := by
  obtain ⟨C', hC'⟩ := a.2
  refine ⟨C + C', ?_⟩
  filter_upwards [h, hC'] with n h h'
  calc _ ≤ (dist (x n) (a.1 n) + dist (a.1 n) 1) / s.val n :=
        div_le_div_of_nonneg_right (dist_triangle _ _ _) (s.pos n).le
    _ ≤ _ := by rw [add_div]; exact add_le_add h h'

/-- The constant sequence `1`. -/
def oneSeq : Bounded G s := ⟨fun _ ↦ 1, 0, by simp⟩

instance : Nonempty (ConeSpace G s) := ⟨cl oneSeq⟩

/-! ## Completeness -/

/-- Every cone is complete, by a diagonal argument. -/
theorem complete (top : Tendsto s.val (ω : Filter ℕ) atTop) : CompleteSpace (ConeSpace G s) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun N ↦ (1 / 2 : ℝ) ^ N)
    (fun N ↦ by positivity) fun u hu ↦ ?_
  choose a ha using fun k ↦ cl_surjective (u k)
  let A : ℕ → ℕ → Prop := fun n k ↦ ∀ i ≤ k, dist ((a i).1 n) ((a k).1 n) / s.val n < (1 / 2) ^ i
  have hA : ∀ k, ∀ᶠ n in (ω : Filter ℕ), A n k := fun k ↦ by
    refine (Set.finite_Iic k).eventually_all.2 fun i hi ↦ ?_
    refine (tendsto_cl (a i) (a k)).eventually_lt_const ?_
    rw [ha, ha]; exact hu i i k le_rfl hi
  let κ : ℕ → ℕ := fun n ↦ Nat.findGreatest (A n) ⌊s.val n⌋₊
  have key : ∀ N, ∀ᶠ n in (ω : Filter ℕ),
      dist ((a (κ n)).1 n) ((a N).1 n) / s.val n ≤ (1 / 2) ^ N := fun N ↦ by
    filter_upwards [hA N, top.eventually_ge_atTop (N : ℝ)] with n h1 h2
    have h3 : N ≤ ⌊s.val n⌋₊ := Nat.le_floor h2
    have := Nat.findGreatest_spec h3 h1 N (Nat.le_findGreatest h3 h1)
    rw [dist_comm]; exact this.le
  let b : Bounded G s := ⟨fun n ↦ (a (κ n)).1 n, bounded_of (a 0) (key 0)⟩
  refine ⟨cl b, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [← ha N, dist_comm]
  exact le_of_tendsto (tendsto_cl b (a N)) (key N)

end Metric

/-! ## Geodesics -/

/-- Discrete geodesics, a property of every word metric. -/
def DiscreteGeodesic (G : Type*) [PseudoMetricSpace G] : Prop :=
  ∀ x y : G, ∃ (p : ℕ → G) (L : ℕ), dist x y = L ∧ p 0 = x ∧ p L = y ∧
    ∀ i ≤ L, ∀ j ≤ L, dist (p i) (p j) = |(i : ℝ) - j|

/-- Geodesic space, in the form used by `ConeModels.IsRealTree`. -/
def Geodesic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

/-- The four-point condition without error. -/
def FourPoints (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y z w : X, dist x y + dist z w ≤
    max (dist x z + dist y w) (dist x w + dist y z)

section Geod
variable {G : Type*} [PseudoMetricSpace G] [One G] {s : Scale ω}

theorem geodesic (top : Tendsto s.val (ω : Filter ℕ) atTop) (hG : DiscreteGeodesic G) : Geodesic (ConeSpace G s) := by
  intro x y
  obtain ⟨a, rfl⟩ := cl_surjective x
  obtain ⟨b, rfl⟩ := cl_surjective y
  choose p L hL h0 h1 hp using fun n ↦ hG (a.1 n) (b.1 n)
  set D := dist (cl a) (cl b)
  have hLD : Tendsto (fun n ↦ (L n : ℝ) / s.val n) (ω : Filter ℕ) (𝓝 D) := by
    simpa only [hL] using tendsto_cl a b
  let i : ℝ → ℕ → ℕ := fun t n ↦ min ⌊t * s.val n⌋₊ (L n)
  have hi : ∀ t, 0 ≤ t → Tendsto (fun n ↦ (i t n : ℝ) / s.val n) (ω : Filter ℕ)
      (𝓝 (min t D)) := fun t ht ↦ by
    have h := ((tendsto_nat_floor_mul_div_atTop ht).comp top).min hLD
    refine h.congr fun n ↦ ?_
    simp only [i, Function.comp, Nat.cast_min]
    exact min_div_div_right (s.pos n).le _ _
  have hb : ∀ t, ∀ᶠ n in (ω : Filter ℕ), dist (p n (i t n)) (a.1 n) / s.val n ≤ D + 1 := fun t ↦ by
    filter_upwards [hLD.eventually_le_const (lt_add_one D)] with n hn
    refine le_trans (div_le_div_of_nonneg_right ?_ (s.pos n).le) hn
    have := hp n (i t n) (min_le_right _ _) 0 (Nat.zero_le _)
    rw [h0] at this
    rw [this, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_right _ _
  let γ : ℝ → Bounded G s := fun t ↦ ⟨fun n ↦ p n (i t n), bounded_of a (hb t)⟩
  refine ⟨fun t ↦ cl (γ t), ?_, ?_, fun t ht u hu ↦ ?_⟩
  · refine cl_eq (Tendsto.congr (fun n ↦ ?_) tendsto_const_nhds)
    simp [γ, i, h0]
  · refine cl_eq ?_
    have h := hLD.sub (hi D dist_nonneg)
    simp only [min_self, sub_self] at h
    refine h.congr fun n ↦ ?_
    have := hp n (i D n) (min_le_right _ _) (L n) le_rfl
    rw [h1] at this
    change _ = dist (p n (i D n)) (b.1 n) / s.val n
    rw [this, abs_sub_comm, abs_of_nonneg, sub_div]
    simp [i]
  · refine dist_cl_eq ?_
    have h := ((hi t ht.1).sub (hi u hu.1)).abs
    rw [min_eq_left ht.2, min_eq_left hu.2] at h
    refine h.congr fun n ↦ ?_
    change _ = dist (p n (i t n)) (p n (i u n)) / s.val n
    rw [hp n _ (min_le_right _ _) _ (min_le_right _ _), ← sub_div, abs_div, abs_of_pos (s.pos n)]

/-! ## The four-point condition -/

/-- The four-point condition in the balls of radius `C·dₙ`, with error `o(dₙ)`. -/
def AsymptoticFourPoints (G : Type*) [PseudoMetricSpace G] [One G] (d : ℕ → ℝ) (l : Filter ℕ) :
    Prop :=
  ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ x y z w : G,
    dist x 1 ≤ C * d n → dist y 1 ≤ C * d n → dist z 1 ≤ C * d n → dist w 1 ≤ C * d n →
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + ε * d n

theorem fourPoints (h : AsymptoticFourPoints G s.val (ω : Filter ℕ)) : FourPoints (ConeSpace G s) := by
  intro x y z w
  obtain ⟨a, rfl⟩ := cl_surjective x
  obtain ⟨b, rfl⟩ := cl_surjective y
  obtain ⟨c, rfl⟩ := cl_surjective z
  obtain ⟨e, rfl⟩ := cl_surjective w
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨Ca, ha⟩ := a.2
  obtain ⟨Cb, hb⟩ := b.2
  obtain ⟨Cc, hc⟩ := c.2
  obtain ⟨Ce, he⟩ := e.2
  let C := max 1 (max (max Ca Cb) (max Cc Ce))
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine le_of_tendsto_of_tendsto ((tendsto_cl a b).add (tendsto_cl c e))
    ((((tendsto_cl a c).add (tendsto_cl b e)).max
      ((tendsto_cl a e).add (tendsto_cl b c))).add_const ε) ?_
  filter_upwards [h C hC ε hε, ha, hb, hc, he] with n hn ha hb hc he
  have hs := s.pos n
  have q : ∀ {t K : ℝ}, t / s.val n ≤ K → K ≤ C → t ≤ C * s.val n := fun h1 h2 ↦
    (div_le_iff₀ hs).1 (h1.trans h2)
  have := hn _ _ _ _ (q ha (by simp [C])) (q hb (by simp [C])) (q hc (by simp [C]))
    (q he (by simp [C]))
  have h2 := div_le_div_of_nonneg_right this hs.le
  rw [add_div, add_div, ← max_div_div_right hs.le, mul_div_cancel_right₀ _ hs.ne',
    add_div, add_div] at h2
  exact h2

/-- If there are elements at every distance, the cone has more than one point. -/
theorem nontrivial (top : Tendsto s.val (ω : Filter ℕ) atTop)
    (h : ∀ n : ℕ, ∃ g : G, dist g 1 = n) : Nontrivial (ConeSpace G s) := by
  choose g hg using h
  have hl : Tendsto (fun n ↦ dist (g ⌊1 * s.val n⌋₊) 1 / s.val n) (ω : Filter ℕ) (𝓝 1) := by
    simp only [hg]
    exact (tendsto_nat_floor_mul_div_atTop zero_le_one).comp top
  let a : Bounded G s := ⟨fun n ↦ g ⌊1 * s.val n⌋₊, 2, hl.eventually_le_const (by norm_num)⟩
  refine ⟨cl a, cl oneSeq, fun h ↦ ?_⟩
  have := dist_cl_eq (a := a) (b := oneSeq) hl
  rw [h, dist_self] at this
  exact zero_ne_one this

end Geod
end Cone

end LacunaryHyperbolic
