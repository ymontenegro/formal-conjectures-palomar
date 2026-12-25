/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Isometries between flat tori

Two quotients `V/Λ₁` and `V/Λ₂` by discrete subgroups are isometric as metric spaces if and only
if a linear isometry of `V` maps `Λ₁` onto `Λ₂`. The distance is the quotient distance of Mathlib,
the least distance between representatives.
-/

@[expose] public section

open Metric Topology

namespace ConwaySloane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Projection to the torus. -/
local notation "π[" Λ "]" => (Submodule.Quotient.mk : V → V ⧸ (Λ : Submodule ℤ V))

omit [InnerProductSpace ℝ V] in
lemma exists_radius (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    ∃ r > 0, ∀ l ∈ Λ, ‖l‖ < r → l = 0 := by
  have h : ({0} : Set Λ) ∈ 𝓝 (0 : Λ) := (isOpen_discrete _).mem_nhds rfl
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨r, hr, fun l hl hlr => ?_⟩
  have : (⟨l, hl⟩ : Λ) ∈ ball (0 : Λ) r := by simpa [mem_ball_zero_iff] using hlr
  simpa using hb this

omit [InnerProductSpace ℝ V] in
lemma norm_mk_of_small {Λ : Submodule ℤ V} {r : ℝ} (h : ∀ l ∈ Λ, ‖l‖ < 4 * r → l = 0) {x : V}
    (hx : ‖x‖ < 2 * r) : ‖π[Λ] x‖ = ‖x‖ := by
  refine le_antisymm (Submodule.Quotient.norm_mk_le Λ x) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt (π[Λ] x) (lt_min hε (sub_pos.2 hx))
  have hle := Submodule.Quotient.norm_mk_le Λ x
  have hmem : m - x ∈ Λ := (Submodule.Quotient.eq Λ).1 hm
  have h1 := min_le_left ε (2 * r - ‖x‖)
  have h2 := min_le_right ε (2 * r - ‖x‖)
  have hz := h _ hmem ((norm_sub_le _ _).trans_lt (by linarith))
  rw [sub_eq_zero] at hz
  subst hz
  linarith

omit [InnerProductSpace ℝ V] in
/-- A point of the torus close to the origin has a representative of the same norm. -/
lemma exists_small_lift {Λ : Submodule ℤ V} {r : ℝ} (h : ∀ l ∈ Λ, ‖l‖ < 4 * r → l = 0)
    (y : V ⧸ Λ) (hy : ‖y‖ < r) : ∃ v, π[Λ] v = y ∧ ‖v‖ = ‖y‖ := by
  obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt y (sub_pos.2 hy)
  refine ⟨m, hm, ?_⟩
  rw [← hm, norm_mk_of_small h]
  have := norm_nonneg y
  linarith

variable [FiniteDimensional ℝ V]

/-- A map that preserves distances on a ball and fixes the origin is linear on it. -/
lemma exists_linear {r : ℝ} (hr : 0 < r) (φ : V → V) (h0 : φ 0 = 0)
    (hφ : ∀ u v, ‖u‖ < r → ‖v‖ < r → ‖φ u - φ v‖ = ‖u - v‖) :
    ∃ g : V ≃ₗᵢ[ℝ] V, ∀ u, ‖u‖ < r → φ u = g u := by
  have hn : ∀ u, ‖u‖ < r → ‖φ u‖ = ‖u‖ := fun u hu => by
    simpa [h0] using hφ u 0 hu (by simpa using hr)
  have hi : ∀ u v, ‖u‖ < r → ‖v‖ < r → inner ℝ (φ u) (φ v) = inner ℝ u v := fun u v hu hv => by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      hn u hu, hn v hv, hφ u v hu hv]
  let b := stdOrthonormalBasis ℝ V
  have hb : ∀ i, ‖(r / 2) • b i‖ < r := fun i => by
    rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
  have hr2 : r / 2 ≠ 0 := by positivity
  have hc : Orthonormal ℝ fun i => (r / 2)⁻¹ • φ ((r / 2) • b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, hi _ _ (hb i) (hb j), real_inner_smul_left,
      real_inner_smul_right, orthonormal_iff_ite.1 b.orthonormal i j]
    field_simp
  have hcard : Fintype.card (Fin (Module.finrank ℝ V)) = Module.finrank ℝ V := by simp
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => (r / 2)⁻¹ • φ ((r / 2) • b i)) :=
    (hc.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let c := OrthonormalBasis.mk hc hspan
  refine ⟨b.equiv c (Equiv.refl _), fun u hu => ?_⟩
  refine InnerProductSpace.ext_inner_right_basis c.toBasis fun i => ?_
  have hci : c i = (r / 2)⁻¹ • φ ((r / 2) • b i) := by simp [c]
  have hgi : b.equiv c (Equiv.refl _) (b i) = c i := by simp
  rw [OrthonormalBasis.coe_toBasis]
  conv_rhs => rw [← hgi, LinearIsometryEquiv.inner_map_map]
  rw [hci, real_inner_smul_right, hi _ _ hu (hb i), real_inner_smul_right]
  field_simp

/-- From the tori to the lattices. -/
theorem exists_map_eq_of_isometryEquiv (Λ₁ Λ₂ : Submodule ℤ V) [DiscreteTopology Λ₁]
    [DiscreteTopology Λ₂] (f : (V ⧸ Λ₁) ≃ᵢ (V ⧸ Λ₂)) :
    ∃ g : V ≃ₗᵢ[ℝ] V, g '' (Λ₁ : Set V) = Λ₂ := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_radius Λ₁
  obtain ⟨r₂, hr₂, h₂⟩ := exists_radius Λ₂
  obtain ⟨r, hr, h1, h2⟩ : ∃ r > 0, (∀ l ∈ Λ₁, ‖l‖ < 4 * r → l = 0) ∧
      ∀ l ∈ Λ₂, ‖l‖ < 4 * r → l = 0 := by
    refine ⟨min r₁ r₂ / 4, by positivity, fun l hl h => h₁ l hl ?_, fun l hl h => h₂ l hl ?_⟩
    · linarith [min_le_left r₁ r₂]
    · linarith [min_le_right r₁ r₂]
  -- normalize so that the origin goes to the origin
  let F : V ⧸ Λ₁ → V ⧸ Λ₂ := fun q => f q - f 0
  have F0 : F 0 = 0 := sub_self _
  have hF : ∀ p q, ‖F p - F q‖ = ‖p - q‖ := fun p q => by
    rw [← dist_eq_norm p q, ← f.dist_eq, dist_eq_norm]; congr 1; simp only [F]; abel
  -- around each point, `F` is a linear isometry
  have hloc : ∀ x : V, ∃ g : V ≃ₗᵢ[ℝ] V, ∀ u, ‖u‖ < r →
      F (π[Λ₁] (x + u)) = F (π[Λ₁] x) + π[Λ₂] (g u) := by
    intro x
    have hd : ∀ u v, ‖u‖ < r → ‖v‖ < r →
        ‖F (π[Λ₁] (x + u)) - F (π[Λ₁] (x + v))‖ = ‖u - v‖ := fun u v hu hv => by
      rw [hF, ← Submodule.Quotient.mk_sub, add_sub_add_left_eq_sub,
        norm_mk_of_small h1 ((norm_sub_le _ _).trans_lt (by linarith))]
    have hz : ‖(0 : V)‖ < r := by simpa using hr
    have hl : ∀ u, ∃ v, ‖u‖ < r →
        π[Λ₂] v = F (π[Λ₁] (x + u)) - F (π[Λ₁] x) ∧ ‖v‖ = ‖u‖ := by
      intro u
      by_cases hu : ‖u‖ < r
      · have hn : ‖F (π[Λ₁] (x + u)) - F (π[Λ₁] x)‖ = ‖u‖ := by
          simpa using hd u 0 hu hz
        obtain ⟨v, hv, hv'⟩ := exists_small_lift h2 _ (hn.trans_lt hu)
        exact ⟨v, fun _ => ⟨hv, hv'.trans hn⟩⟩
      · exact ⟨0, fun h => absurd h hu⟩
    choose φ hφ using hl
    have φ0 : φ 0 = 0 := by simpa using (hφ 0 hz).2
    obtain ⟨g, hg⟩ := exists_linear hr φ φ0 fun u v hu hv => by
      have hs : ‖φ u - φ v‖ < 2 * r := (norm_sub_le _ _).trans_lt (by
        rw [(hφ u hu).2, (hφ v hv).2]; linarith)
      rw [← norm_mk_of_small h2 hs, Submodule.Quotient.mk_sub, (hφ u hu).1, (hφ v hv).1,
        sub_sub_sub_cancel_right, hd u v hu hv]
    exact ⟨g, fun u hu => by rw [← hg u hu, (hφ u hu).1]; abel⟩
  choose G hG using hloc
  -- this linear part is the same at all points
  have hconst : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
    rw [mem_ball_iff_norm] at hy
    ext z
    obtain ⟨c, hc, hcz⟩ : ∃ c : ℝ, 0 < c ∧ ‖c • z‖ < r / 2 := by
      refine ⟨r / 2 / (‖z‖ + 1), by positivity, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg z]
    have e1 := hG x ((y - x) + c • z) ((norm_add_le _ _).trans_lt (by linarith))
    have e2 := hG x (y - x) (by linarith)
    have e3 := hG y (c • z) (by linarith)
    rw [← add_assoc, add_sub_cancel, map_add, Submodule.Quotient.mk_add Λ₂, ← add_assoc] at e1
    rw [add_sub_cancel] at e2
    rw [← e2, e3] at e1
    have hmem := (Submodule.Quotient.eq Λ₂).1 (add_left_cancel e1)
    have hsm : ‖G y (c • z) - G x (c • z)‖ < 4 * r := (norm_sub_le _ _).trans_lt (by
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; linarith)
    have hz := sub_eq_zero.1 (h2 _ hmem hsm)
    rw [map_smul, map_smul] at hz
    exact smul_right_injective V hc.ne' hz
  have hG0 : ∀ x, G x = G 0 := fun x => hconst.apply_eq_of_preconnectedSpace x 0
  have hglob : ∀ x : V, F (π[Λ₁] x) = π[Λ₂] (G 0 x) := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / r)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hu : ‖(n : ℝ)⁻¹ • x‖ < r := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_lt_iff₀ hn0]
      rwa [div_lt_iff₀ hr] at hn
    have hk : ∀ k : ℕ, F (π[Λ₁] ((k : ℝ) • (n : ℝ)⁻¹ • x)) =
        π[Λ₂] (G 0 ((k : ℝ) • (n : ℝ)⁻¹ • x)) := by
      intro k
      induction k with
      | zero => simp [F0]
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul, hG _ _ hu, hG0, ih, map_add,
          Submodule.Quotient.mk_add]
    simpa [smul_smul, hn0.ne'] using hk n
  have hFinj : ∀ q, F q = 0 → q = 0 := fun q hq => f.injective (sub_eq_zero.1 hq)
  refine ⟨G 0, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    have := hglob l
    rw [(Submodule.Quotient.mk_eq_zero Λ₁).2 hl, F0] at this
    exact (Submodule.Quotient.mk_eq_zero Λ₂).1 this.symm
  · intro l hl
    refine ⟨(G 0).symm l, ?_, by simp⟩
    refine (Submodule.Quotient.mk_eq_zero Λ₁).1 (hFinj _ ?_)
    rw [hglob, LinearIsometryEquiv.apply_symm_apply]
    exact (Submodule.Quotient.mk_eq_zero Λ₂).2 hl

omit [FiniteDimensional ℝ V] in
/-- From the lattices to the tori. -/
theorem nonempty_isometryEquiv_of_map_eq (Λ₁ Λ₂ : Submodule ℤ V) (g : V ≃ₗᵢ[ℝ] V)
    (hg : g '' (Λ₁ : Set V) = Λ₂) : Nonempty ((V ⧸ Λ₁) ≃ᵢ (V ⧸ Λ₂)) := by
  let e : V ≃ₗ[ℤ] V := g.toLinearEquiv.toAddEquiv.toIntLinearEquiv
  have he : ∀ x, e x = g x := fun _ => rfl
  have hmap : Λ₁.map (e : V →ₗ[ℤ] V) = Λ₂ := SetLike.coe_injective (by
    rw [Submodule.map_coe]; exact hg)
  let q := Submodule.Quotient.equiv Λ₁ Λ₂ e hmap
  have hq : ∀ x, q (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) := fun _ => rfl
  have hle : ∀ p, ‖q p‖ = ‖p‖ := by
    intro p
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
      (le_of_forall_pos_lt_add fun ε hε => ?_)
    · obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt p hε
      rw [hq]
      refine (Submodule.Quotient.norm_mk_le Λ₂ _).trans_lt ?_
      rwa [g.norm_map]
    · obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt (q p) hε
      have : p = Submodule.Quotient.mk (g.symm m) := q.injective (by rw [hq]; simp [hm])
      rw [this]
      refine (Submodule.Quotient.norm_mk_le Λ₁ _).trans_lt ?_
      rwa [g.symm.norm_map, ← this]
  exact ⟨⟨q.toEquiv, Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← hle (x - y)]; exact congrArg _ (map_sub q x y).symm⟩⟩

/-- Two flat tori are isometric exactly when their lattices are. -/
theorem torus_isometric_iff (Λ₁ Λ₂ : Submodule ℤ V) [DiscreteTopology Λ₁] [DiscreteTopology Λ₂] :
    Nonempty ((V ⧸ Λ₁) ≃ᵢ (V ⧸ Λ₂)) ↔ ∃ g : V ≃ₗᵢ[ℝ] V, g '' (Λ₁ : Set V) = Λ₂ :=
  ⟨fun ⟨f⟩ => exists_map_eq_of_isometryEquiv Λ₁ Λ₂ f,
    fun ⟨g, hg⟩ => nonempty_isometryEquiv_of_map_eq Λ₁ Λ₂ g hg⟩

end ConwaySloane
