/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.TreeSection

@[expose] public section

/-!
# The cone of a central extension (5.2, 5.4 and 5.6 in the paper)

Let `π : G →* H` have central kernel, with left-invariant metrics, where `π` is 1-Lipschitz and has
lifts at the right distance. If the cone of `H` satisfies the four-point condition, the cone of `G`
is 3-bi-Lipschitz equivalent to the product of the cones of `H` and of the kernel with the induced
metric.
-/

noncomputable section
namespace LacunaryHyperbolic

open Filter Topology

namespace Cone

variable {ω : Ultrafilter ℕ} {G H : Type*} [Group G] [Group H] [MetricSpace G] [MetricSpace H]

/-- Metric data of the projection; word metrics with compatible generators satisfy them. -/
structure Submetry (π : G →* H) : Prop where
  left_inv : ∀ a x y : G, dist (a * x) (a * y) = dist x y
  lip : ∀ x y, dist (π x) (π y) ≤ dist x y
  lev : ∀ (x : G) (b : H), ∃ f, π f = b ∧ dist x f = dist (π x) b

variable {π : G →* H} {s : Scale ω}

/-- The image of a bounded sequence. -/
def imS (h : Submetry π) (a : Bounded G s) : Bounded H s :=
  ⟨fun n ↦ π (a.1 n), by
    obtain ⟨C, hC⟩ := a.2
    refine ⟨C, hC.mono fun n hn ↦ le_trans ?_ hn⟩
    have := h.lip (a.1 n) 1
    rw [map_one] at this
    exact div_le_div_of_nonneg_right this (s.pos n).le⟩

theorem dist_imS (h : Submetry π) (a b : Bounded G s) :
    dist (cl (imS h a)) (cl (imS h b)) ≤ dist (cl a) (cl b) :=
  le_of_tendsto_of_tendsto' (tendsto_cl _ _) (tendsto_cl a b) fun n ↦
    div_le_div_of_nonneg_right (h.lip _ _) (s.pos n).le

/-- A chosen representative of a point of the cone. -/
def rep {K : Type*} [PseudoMetricSpace K] [One K] (x : ConeSpace K s) : Bounded K s :=
  (cl_surjective x).choose

@[simp] theorem cl_rep {K : Type*} [PseudoMetricSpace K] [One K] (x : ConeSpace K s) : cl (rep x) = x :=
  (cl_surjective x).choose_spec

/-- The induced map between cones (5.1 in the paper). -/
def im (h : Submetry π) (x : ConeSpace G s) : ConeSpace H s := cl (imS h (rep x))

theorem im_cl (h : Submetry π) (a : Bounded G s) : im h (cl a) = cl (imS h a) := by
  refine dist_le_zero.1 ((dist_imS h _ _).trans ?_)
  rw [cl_rep, dist_self]

theorem dist_im (h : Submetry π) (x y : ConeSpace G s) : dist (im h x) (im h y) ≤ dist x y := by
  refine (dist_imS h (rep x) (rep y)).trans ?_
  rw [cl_rep, cl_rep]

/-- Lifting at the right distance (5.4 in the paper). -/
theorem im_lev (h : Submetry π) (x : ConeSpace G s) (b : ConeSpace H s) :
    ∃ f, im h f = b ∧ dist x f = dist (im h x) b := by
  obtain ⟨a, rfl⟩ := cl_surjective x
  obtain ⟨c, rfl⟩ := cl_surjective b
  choose f hf hd using fun n ↦ h.lev (a.1 n) (c.1 n)
  have ht := tendsto_cl (imS h a) c
  let F : Bounded G s := ⟨f, bounded_of a (C := dist (cl (imS h a)) (cl c) + 1) (by
    filter_upwards [ht.eventually_le_const (lt_add_one _)] with n hn
    rw [dist_comm, hd]; exact hn)⟩
  refine ⟨cl F, ?_, ?_⟩
  · rw [im_cl]; congr 1; exact Subtype.ext (funext hf)
  · rw [im_cl]
    exact dist_cl_eq (ht.congr fun n ↦ by change _ = dist (a.1 n) (f n) / _; rw [hd]; rfl)

section Action
variable (h : Submetry π) (hc : π.ker ≤ Subgroup.center G)

/-- Action of a sequence of the kernel on a sequence of `G`. -/
def act (z : Bounded π.ker s) (a : Bounded G s) : Bounded G s :=
  ⟨fun n ↦ (z.1 n : G) * a.1 n, by
    obtain ⟨C, hC⟩ := z.2
    refine bounded_of a (C := C) ?_
    filter_upwards [hC] with n hn
    refine le_trans (le_of_eq ?_) hn
    have e := Subgroup.mem_center_iff.1 (hc (z.1 n).2) (a.1 n)
    have := h.left_inv (a.1 n) (z.1 n) 1
    rw [mul_one, e] at this
    rw [this]; rfl⟩

theorem dist_act_right (z : Bounded π.ker s) (a b : Bounded G s) :
    dist (cl (act h hc z a)) (cl (act h hc z b)) = dist (cl a) (cl b) :=
  dist_cl_eq ((tendsto_cl a b).congr fun n ↦ by
    change _ = dist ((z.1 n : G) * a.1 n) ((z.1 n : G) * b.1 n) / _
    rw [h.left_inv])

theorem dist_act_left (z w : Bounded π.ker s) (a : Bounded G s) :
    dist (cl (act h hc z a)) (cl (act h hc w a)) = dist (cl z) (cl w) :=
  dist_cl_eq ((tendsto_cl z w).congr fun n ↦ by
    change _ = dist ((z.1 n : G) * a.1 n) ((w.1 n : G) * a.1 n) / _
    rw [← Subgroup.mem_center_iff.1 (hc (z.1 n).2), ← Subgroup.mem_center_iff.1 (hc (w.1 n).2),
      h.left_inv]
    rfl)

theorem im_act (z : Bounded π.ker s) (a : Bounded G s) : im h (cl (act h hc z a)) = im h (cl a) := by
  rw [im_cl, im_cl]; congr 1
  refine Subtype.ext (funext fun n ↦ ?_)
  change π ((z.1 n : G) * a.1 n) = π (a.1 n)
  rw [map_mul, (MonoidHom.mem_ker).1 (z.1 n).2, one_mul]

/-- The kernel acts transitively on each fibre (5.2(d) in the paper). The representative is
corrected by a short lift, so that the quotient of the two sequences lies in the kernel. -/
theorem transitive (a b : Bounded G s) (hab : im h (cl a) = im h (cl b)) :
    ∃ z : Bounded π.ker s, cl (act h hc z a) = cl b := by
  rw [im_cl, im_cl] at hab
  choose f hf hd using fun n ↦ h.lev (b.1 n) (π (a.1 n))
  have ht : Tendsto (fun n ↦ dist (f n) (b.1 n) / s.val n) (ω : Filter ℕ) (𝓝 0) := by
    have := tendsto_cl (imS h b) (imS h a)
    rw [hab, dist_self] at this
    exact this.congr fun n ↦ by rw [dist_comm (f n), hd]; rfl
  let z : ℕ → π.ker := fun n ↦ ⟨f n * (a.1 n)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hf, mul_inv_cancel]⟩
  have hz : ∀ n, (z n : G) * a.1 n = f n := fun n ↦ inv_mul_cancel_right _ _
  have hz1 : ∀ n, dist (z n) 1 = dist (f n) (a.1 n) := fun n ↦ by
    have e := Subgroup.mem_center_iff.1 (hc (z n).2) (a.1 n)
    have := h.left_inv (a.1 n) (z n) 1
    rw [mul_one, e, hz] at this
    rw [this]; rfl
  refine ⟨⟨z, dist (cl b) (cl a) + 1, ?_⟩, ?_⟩
  · have h2 := ht.add (tendsto_cl b a)
    rw [zero_add] at h2
    filter_upwards [h2.eventually_le_const (lt_add_one _)] with n hn
    rw [hz1]
    refine le_trans ?_ hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (s.pos n).le
  · exact cl_eq (ht.congr fun n ↦ by
      change _ = dist ((z n : G) * a.1 n) (b.1 n) / _
      rw [hz])

include h hc in
/-- Theorem 5.6 of the paper. -/
theorem product (top : Tendsto s.val (ω : Filter ℕ) atTop) (hG : DiscreteGeodesic G)
    (hH : FourPoints (ConeSpace H s)) :
    ∃ f : ConeSpace G s ≃ ConeSpace H s × ConeSpace π.ker s, ∀ x y,
      dist (f x).1 (f y).1 + dist (f x).2 (f y).2 ≤ 3 * dist x y ∧
      dist x y ≤ dist (f x).1 (f y).1 + dist (f x).2 (f y).2 := by
  have := complete (G := G) top
  obtain ⟨σ, hσ, hiso, -⟩ := exists_section (geodesic top hG) hH (dist_im h) (im_lev h)
    (cl (oneSeq : Bounded G s))
  let κ : ConeSpace H s × ConeSpace π.ker s → ConeSpace G s := fun p ↦ cl (act h hc (rep p.2) (rep (σ p.1)))
  have hκ : ∀ p, im h (κ p) = p.1 := fun p ↦ by
    change im h (cl (act h hc _ _)) = _
    rw [im_act, cl_rep, hσ]
  have l1 : ∀ (z : ConeSpace π.ker s) t u, dist (κ (t, z)) (κ (u, z)) = dist t u := fun z t u ↦ by
    change dist (cl (act h hc _ _)) (cl (act h hc _ _)) = _
    rw [dist_act_right, cl_rep, cl_rep, hiso.dist_eq]
  have l2 : ∀ (z w : ConeSpace π.ker s) t, dist (κ (t, z)) (κ (t, w)) = dist z w := fun z w t ↦ by
    change dist (cl (act h hc _ _)) (cl (act h hc _ _)) = _
    rw [dist_act_left, cl_rep, cl_rep]
  have up : ∀ p q, dist (κ p) (κ q) ≤ dist p.1 q.1 + dist p.2 q.2 := fun ⟨t, z⟩ ⟨u, w⟩ ↦
    (dist_triangle _ (κ (u, z)) _).trans (by rw [l1, l2])
  have lo : ∀ p q, dist p.1 q.1 + dist p.2 q.2 ≤ 3 * dist (κ p) (κ q) := fun ⟨t, z⟩ ⟨u, w⟩ ↦ by
    have a1 := dist_im h (κ (t, z)) (κ (u, w))
    rw [hκ, hκ] at a1
    have a2 := dist_triangle (κ (t, z)) (κ (u, w)) (κ (t, w))
    rw [l2, l1, dist_comm u] at a2
    change dist t u + dist z w ≤ _
    change dist t u ≤ _ at a1
    linarith
  have bij : Function.Bijective κ := by
    refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
    · have := lo p q
      rw [hpq, dist_self, mul_zero] at this
      have e1 := dist_nonneg (x := p.1) (y := q.1)
      have e2 := dist_nonneg (x := p.2) (y := q.2)
      exact Prod.ext (dist_le_zero.1 (by linarith)) (dist_le_zero.1 (by linarith))
    · obtain ⟨z, hz⟩ := transitive h hc (rep (σ (im h x))) (rep x) (by rw [cl_rep, cl_rep, hσ])
      refine ⟨(im h x, cl z), ?_⟩
      rw [cl_rep] at hz
      refine Eq.trans (dist_le_zero.1 (le_of_eq ?_)) hz
      change dist (cl (act h hc _ _)) (cl (act h hc _ _)) = _
      rw [dist_act_left, cl_rep, dist_self]
  let e := Equiv.ofBijective κ bij
  refine ⟨e.symm, fun x y ↦ ?_⟩
  have hx : κ (e.symm x) = x := e.apply_symm_apply x
  have hy : κ (e.symm y) = y := e.apply_symm_apply y
  have a := lo (e.symm x) (e.symm y)
  have b := up (e.symm x) (e.symm y)
  rw [hx, hy] at a b
  exact ⟨a, b⟩

end Action
end Cone

end LacunaryHyperbolic
