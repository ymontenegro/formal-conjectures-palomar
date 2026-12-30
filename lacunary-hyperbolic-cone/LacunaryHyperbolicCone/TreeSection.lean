/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.Ultralimit

@[expose] public section

/-!
# Isometric section over a tree (5.3 and 5.5 in the paper), abstract metric version

The map `α : X → T` is 1-Lipschitz and every point of `T` lifts at the right distance from any
`x : X` (5.4 in the paper). If `X` is complete and geodesic and `T` satisfies the four-point
condition, there is an isometric section through any point. The proof applies Zorn's lemma to the
sets `E ⊆ X` on which `α` is isometric and whose image is star-shaped about the base point;
completeness shows that the image of a maximal set is closed, before it is extended.
-/

namespace LacunaryHyperbolic

open Filter Topology Set

namespace Cone

variable {X T : Type*} [MetricSpace X] [MetricSpace T]

/-- A lift of a segment of `T` from a given point of `X`. -/
theorem lift_segment (hX : Geodesic X) {α : X → T}
    (h1 : ∀ x y, dist (α x) (α y) ≤ dist x y)
    (hl : ∀ x b, ∃ f, α f = b ∧ dist x f = dist (α x) b) (x : X) (b : T) :
    ∃ J : ℝ → X, J 0 = x ∧ α (J (dist (α x) b)) = b ∧
      ∀ s ∈ Icc 0 (dist (α x) b), ∀ t ∈ Icc 0 (dist (α x) b),
        dist (J s) (J t) = |s - t| ∧ dist (α (J s)) (α (J t)) = |s - t| := by
  obtain ⟨f, rfl, hf⟩ := hl x b
  obtain ⟨J, h0, hD, hJ⟩ := hX x f
  rw [hf] at hD hJ
  refine ⟨J, h0, by rw [hD], ?_⟩
  have key : ∀ s ∈ Icc 0 (dist (α x) (α f)), ∀ t ∈ Icc 0 (dist (α x) (α f)), s ≤ t →
      dist (α (J s)) (α (J t)) = |s - t| := by
    intro s hs t ht hst
    refine le_antisymm ((h1 _ _).trans (hJ s hs t ht).le) ?_
    have a1 := (h1 (J 0) (J s)).trans (hJ 0 ⟨le_rfl, dist_nonneg⟩ s hs).le
    have a2 := (h1 (J t) (J _)).trans (hJ t ht _ ⟨dist_nonneg, le_rfl⟩).le
    rw [h0, zero_sub, abs_neg, abs_of_nonneg hs.1] at a1
    rw [hD, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at a2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [dist_triangle4 (α x) (α (J s)) (α (J t)) (α f)]
  intro s hs t ht
  refine ⟨hJ s hs t ht, ?_⟩
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · rw [dist_comm, abs_sub_comm]; exact key t ht s hs h

/-- Partial sections: `α` is isometric on `E` and `α '' E` is star-shaped about `α y`. -/
def PartialSection (α : X → T) (y : X) : Set (Set X) :=
  {E | y ∈ E ∧ (∀ p ∈ E, ∀ q ∈ E, dist p q ≤ dist (α p) (α q)) ∧
    ∀ p ∈ E, ∀ m, dist (α y) m + dist m (α p) ≤ dist (α y) (α p) → ∃ q ∈ E, α q = m}

theorem exists_maximal (α : X → T) (y : X) : ∃ E, Maximal (· ∈ PartialSection α y) E := by
  have h0 : {y} ∈ PartialSection α y := by
    refine ⟨rfl, ?_, ?_⟩
    · rintro p rfl q rfl; simp
    · rintro p rfl m hm
      refine ⟨p, rfl, ?_⟩
      rw [dist_self, dist_comm m] at hm
      exact dist_le_zero.1 (by linarith [dist_nonneg (x := α p) (y := m)])
  obtain ⟨E, -, hE⟩ := zorn_subset_nonempty (PartialSection α y) (fun c hc hch hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, (hc hs).1⟩
    · rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩
      rcases hch.total hs ht with h | h
      · exact (hc ht).2.1 p (h hp) q hq
      · exact (hc hs).2.1 p hp q (h hq)
    · rintro p ⟨s, hs, hp⟩ m hm
      obtain ⟨q, hq, h⟩ := (hc hs).2.2 p hp m hm
      exact ⟨q, ⟨s, hs, hq⟩, h⟩) {y} h0
  exact ⟨E, hE⟩

/-- The image of a maximal partial section is closed. -/
theorem isClosed_image [CompleteSpace X] (hT : FourPoints T) {α : X → T}
    (h1 : ∀ x y, dist (α x) (α y) ≤ dist x y) {y : X} {E : Set X}
    (hE : Maximal (· ∈ PartialSection α y) E) (a : T) (ha : ∀ ε > 0, ∃ p ∈ E, dist (α p) a < ε) :
    ∃ p ∈ E, α p = a := by
  obtain ⟨hy, hi, hst⟩ := hE.prop
  choose p hp hpa using fun k : ℕ ↦ ha (1 / ((k : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun k ↦ α (p k)) atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hpa k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hc : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ (hi _ (hp m) _ (hp n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hα : Continuous α := (LipschitzWith.mk_one h1).continuous
  have hxa : α x = a := tendsto_nhds_unique ((hα.tendsto x).comp hx) hlim
  have hxq : ∀ q ∈ E, dist x q ≤ dist (α x) (α q) := fun q hq ↦ by
    rw [hxa]
    exact le_of_tendsto_of_tendsto' (hx.dist tendsto_const_nhds) (hlim.dist tendsto_const_nhds)
      fun k ↦ hi _ (hp k) _ hq
  have hE' : insert x E ∈ PartialSection α y := by
    refine ⟨Or.inr hy, ?_, ?_⟩
    · rintro p (rfl | hp) q (rfl | hq)
      · simp
      · exact hxq q hq
      · rw [dist_comm, dist_comm (α p)]; exact hxq p hp
      · exact hi p hp q hq
    · rintro q (rfl | hq) m hm
      · by_cases hma : m = α q
        · exact ⟨q, Or.inl rfl, hma.symm⟩
        obtain ⟨r, hr, hra⟩ := ha (dist m (α q)) (dist_pos.2 hma)
        rw [← hxa] at hra
        obtain ⟨u, hu, h⟩ := hst r hr m (by
          have h4 := hT (α r) m (α y) (α q)
          rcases le_max_iff.1 h4 with h | h
          · linarith [dist_comm (α r) m, dist_comm (α r) (α y)]
          · linarith [dist_comm m (α y), dist_nonneg (x := α r) (y := m)])
        exact ⟨u, Or.inr hu, h⟩
      · obtain ⟨u, hu, h⟩ := hst q hq m hm
        exact ⟨u, Or.inr hu, h⟩
  exact ⟨x, hE.le_of_ge hE' (subset_insert _ _) (mem_insert _ _), hxa⟩

/-- A maximal partial section is defined on all of `T`. -/
theorem image_eq_univ [CompleteSpace X] (hX : Geodesic X) (hT : FourPoints T) {α : X → T}
    (h1 : ∀ x y, dist (α x) (α y) ≤ dist x y)
    (hl : ∀ x b, ∃ f, α f = b ∧ dist x f = dist (α x) b) {y : X} {E : Set X}
    (hE : Maximal (· ∈ PartialSection α y) E) (b : T) : ∃ p ∈ E, α p = b := by
  obtain ⟨hy, hi, hst⟩ := hE.prop
  obtain ⟨J, hJ0, hJD, hJ⟩ := lift_segment hX h1 hl y b
  set D := dist (α y) b with hD
  have hD0 : 0 ≤ D := dist_nonneg
  -- distances to the endpoints
  have e0 : ∀ s ∈ Icc 0 D, dist (α y) (α (J s)) = s := fun s hs ↦ by
    have := (hJ 0 ⟨le_rfl, hD0⟩ s hs).2
    rwa [hJ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
  have e1 : ∀ s ∈ Icc 0 D, dist (α (J s)) b = D - s := fun s hs ↦ by
    have := (hJ s hs D ⟨hD0, le_rfl⟩).2
    rwa [hJD, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at this
  -- last point of the segment in the image
  let S : Set ℝ := {s | s ∈ Icc 0 D ∧ ∃ q ∈ E, α q = α (J s)}
  have hS0 : S.Nonempty := ⟨0, ⟨le_rfl, hD0⟩, y, hy, by rw [hJ0]⟩
  have hSb : BddAbove S := ⟨D, fun s hs ↦ hs.1.2⟩
  set s0 := sSup S
  have hs0 : s0 ∈ Icc 0 D :=
    ⟨le_csSup hSb ⟨⟨le_rfl, hD0⟩, y, hy, by rw [hJ0]⟩, csSup_le hS0 fun s hs ↦ hs.1.2⟩
  obtain ⟨p, hp, hpa⟩ := isClosed_image hT h1 hE (α (J s0)) fun ε hε ↦ by
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup hS0 (sub_lt_self s0 hε)
    obtain ⟨q, hq, h⟩ := hs.2
    refine ⟨q, hq, ?_⟩
    rw [h, (hJ s hs.1 s0 hs0).2, abs_sub_comm, abs_of_nonneg (by linarith [le_csSup hSb hs])]
    linarith
  -- `α p` is the gate of `b` in the image
  have gate : ∀ q ∈ E, dist (α q) (α p) + dist (α p) b ≤ dist (α q) b := by
    intro q hq
    set t := α q
    let r := (dist t (α y) - dist t b + D) / 2
    have hr : r ∈ Icc 0 D := by
      constructor
      · have := dist_triangle t (α y) b; simp only [r]; linarith
      · have := dist_triangle t b (α y); rw [dist_comm b, ← hD] at this; simp only [r]; linarith
    have hr0 : r ≤ s0 := by
      refine le_csSup hSb ⟨hr, hst q hq _ ?_⟩
      have h4 := hT t (α (J r)) (α y) b
      rw [e1 r hr, dist_comm (α (J r)) (α y), e0 r hr, ← hD] at h4
      rw [e0 r hr, dist_comm _ t, dist_comm (α y)]
      rcases le_max_iff.1 h4 with h | h <;> simp only [r] at h ⊢ <;> linarith
    have h4 := hT t (α (J s0)) (α y) b
    rw [e1 s0 hs0, dist_comm (α (J s0)) (α y), e0 s0 hs0, ← hD] at h4
    rw [hpa, e1 s0 hs0]
    rcases le_max_iff.1 h4 with h | h <;> simp only [r] at hr0 <;> linarith
  -- the segment `[α p, b]` is added
  obtain ⟨K, hK0, hKD, hK⟩ := lift_segment hX h1 hl p b
  set D' := dist (α p) b
  have hD'0 : 0 ≤ D' := dist_nonneg
  have k0 : ∀ s ∈ Icc 0 D', dist p (K s) = s := fun s hs ↦ by
    have := (hK 0 ⟨le_rfl, hD'0⟩ s hs).1
    rwa [hK0, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
  have k1 : ∀ s ∈ Icc 0 D', dist (α (K s)) b = D' - s := fun s hs ↦ by
    have := (hK s hs D' ⟨hD'0, le_rfl⟩).2
    rwa [hKD, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at this
  have cross : ∀ q ∈ E, ∀ s ∈ Icc 0 D', dist (α q) (α p) + s ≤ dist (α q) (α (K s)) :=
    fun q hq s hs ↦ by linarith [gate q hq, k1 s hs, dist_triangle (α q) (α (K s)) b]
  have cross' : ∀ q ∈ E, ∀ s ∈ Icc 0 D', dist q (K s) ≤ dist (α q) (α (K s)) :=
    fun q hq s hs ↦ by linarith [cross q hq s hs, k0 s hs, dist_triangle q p (K s), hi q hq p hp]
  have cross'' : ∀ s ∈ Icc 0 D', dist (α y) (α (K s)) = dist (α y) (α p) + s := fun s hs ↦
    le_antisymm (by linarith [dist_triangle (α y) (α p) (α (K s)), h1 p (K s), k0 s hs])
      (cross y hy s hs)
  have hE' : E ∪ K '' Icc 0 D' ∈ PartialSection α y := by
    refine ⟨Or.inl hy, ?_, ?_⟩
    · rintro q (hq | ⟨s, hs, rfl⟩) r (hr | ⟨t, ht, rfl⟩)
      · exact hi q hq r hr
      · exact cross' q hq t ht
      · rw [dist_comm, dist_comm (α _)]; exact cross' r hr s hs
      · rw [(hK s hs t ht).1, (hK s hs t ht).2]
    · rintro q (hq | ⟨s, hs, rfl⟩) m hm
      · obtain ⟨u, hu, h⟩ := hst q hq m hm
        exact ⟨u, Or.inl hu, h⟩
      rw [cross'' s hs] at hm
      have hb : dist (α y) b = dist (α y) (α p) + D' := by
        have := cross'' D' ⟨hD'0, le_rfl⟩
        rwa [hKD] at this
      have hmb : dist (α y) m + dist m b ≤ dist (α y) b := by
        linarith [dist_triangle m (α (K s)) b, k1 s hs]
      rcases le_total (dist (α y) m) (dist (α y) (α p)) with h | h
      · obtain ⟨u, hu, h⟩ := hst p hp m (by
          have h4 := hT m (α p) (α y) b
          rcases le_max_iff.1 h4 with h | h <;>
            linarith [dist_comm m (α y), dist_comm (α p) (α y)])
        exact ⟨u, Or.inl hu, h⟩
      · set u := dist (α y) m - dist (α y) (α p) with hu
        have hu' : u ∈ Icc 0 D' :=
          ⟨by linarith, by linarith [dist_nonneg (x := m) (y := b)]⟩
        refine ⟨K u, Or.inr ⟨u, hu', rfl⟩, dist_le_zero.1 ?_⟩
        have h4 := hT (α (K u)) m (α y) b
        have c := cross'' u hu'
        have c1 := k1 u hu'
        rcases le_max_iff.1 h4 with h | h <;>
          linarith [dist_comm m (α y), dist_comm (α (K u)) (α y)]
  exact ⟨K D', hE.le_of_ge hE' subset_union_left (Or.inr ⟨D', ⟨hD'0, le_rfl⟩, rfl⟩), hKD⟩

/-- Proposition 5.3 of the paper: isometric section through a given point. -/
theorem exists_section [CompleteSpace X] (hX : Geodesic X) (hT : FourPoints T) {α : X → T}
    (h1 : ∀ x y, dist (α x) (α y) ≤ dist x y)
    (hl : ∀ x b, ∃ f, α f = b ∧ dist x f = dist (α x) b) (y : X) :
    ∃ σ : T → X, (∀ t, α (σ t) = t) ∧ Isometry σ ∧ σ (α y) = y := by
  obtain ⟨E, hE⟩ := exists_maximal α y
  choose σ hσ hs using image_eq_univ hX hT h1 hl hE
  refine ⟨σ, hs, Isometry.of_dist_eq fun a b ↦ le_antisymm ?_ ?_, dist_le_zero.1 ?_⟩
  · simpa only [hs] using hE.prop.2.1 _ (hσ a) _ (hσ b)
  · simpa only [hs] using h1 (σ a) (σ b)
  · simpa only [hs, dist_self] using hE.prop.2.1 _ (hσ (α y)) _ hE.prop.1

end Cone

end LacunaryHyperbolic
