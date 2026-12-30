/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.Assembly
public import LacunaryHyperbolicCone.CentralExtension

@[expose] public section

/-!
# Steps about asymptotic cones

Proofs of `ConeExists`, `ConeIsTree`, `ConeProduct` and `FourPointLimit`, and a criterion for a cone
to have more than one point.
-/

noncomputable section
namespace LacunaryHyperbolic

open Filter Topology ConeModels

namespace Cone

theorem iso_of_surj {S X Y : Type*} [MetricSpace X] [MetricSpace Y] (p : S → X) (q : S → Y)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ a b, dist (p a) (p b) = dist (q a) (q b)) :
    ∃ e : X ≃ Y, ∀ x y, dist (e x) (e y) = dist x y := by
  choose r hr using hp
  have hd : ∀ x y, dist (q (r x)) (q (r y)) = dist x y := fun x y ↦ by rw [← h, hr, hr]
  refine ⟨Equiv.ofBijective (fun x ↦ q (r x)) ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩, hd⟩
  · exact dist_eq_zero.1 (by rw [← hd]; exact dist_eq_zero.2 hxy)
  · obtain ⟨a, rfl⟩ := hq y
    refine ⟨p a, dist_eq_zero.1 ?_⟩
    change dist (q (r (p a))) (q a) = 0
    rw [← h, hr, dist_self]

section Model
variable {G : Type} [Group G] [MetricSpace G] {ω : Ultrafilter ℕ}

/-- The constructed cone, as a `ConeModel`. -/
def model (s : Scale ω) : ConeModel G s.val ω where
  Carrier := ConeSpace G s
  metric := inferInstance
  project := cl
  surjective := cl_surjective
  distance_limit := tendsto_cl

/-- Every `ConeModel` is isometric to the constructed cone. -/
theorem model_unique (s : Scale ω) (M : ConeModel G s.val ω) :
    ∃ e : M.Carrier ≃ ConeSpace G s, ∀ x y, dist (e x) (e y) = dist x y :=
  iso_of_surj M.project cl M.surjective cl_surjective fun a b ↦
    tendsto_nhds_unique (M.distance_limit a b) (tendsto_cl a b)

end Model

/-! ## The word metric -/
section Words
variable {G H : Type} [Group G] [Group H] (P : Group.Generators G (Fin 2))
  (Q : Group.Generators H (Fin 2))

theorem wm_dist (x y : G) : (Assembly.wm P).dist x y = P.wordLength (x⁻¹ * y) := rfl

theorem discreteGeodesic_wm : @DiscreteGeodesic G (Assembly.wm P).toPseudoMetricSpace := by
  let := Assembly.wm P
  have hd : ∀ x y : G, dist x y = P.wordLength (x⁻¹ * y) := wm_dist P
  intro x y
  obtain ⟨l, hl, hxy⟩ := P.exists_isGeodesic (x⁻¹ * y)
  have hlen : dist x y = l.length := by rw [hd, ← hxy, hl.eq]
  let p : ℕ → G := fun i ↦ x * P.wordProd (l.take i)
  have p0 : p 0 = x := by simp [p]
  have pL : p l.length = y := by simp [p, hxy]
  have up : ∀ i j, i ≤ j → dist (p i) (p j) ≤ (j : ℝ) - i := fun i j hij ↦ by
    have e : (p i)⁻¹ * p j = P.wordProd ((l.take j).drop i) := by
      have : l.take j = l.take i ++ (l.take j).drop i := by
        conv_lhs => rw [← List.take_append_drop i (l.take j), List.take_take, min_eq_left hij]
      simp only [p]
      rw [this, P.wordProd_append, ← this]; group
    rw [hd, e, ← Nat.cast_sub hij]
    refine Nat.cast_le.2 ((P.wordLength_wordProd_le _).trans ?_)
    simp only [List.length_drop, List.length_take]; omega
  have key : ∀ i j, i ≤ j → j ≤ l.length → dist (p i) (p j) = |(i : ℝ) - j| := fun i j hij hj ↦ by
    have a := up 0 i (Nat.zero_le _)
    have b := up i j hij
    have c := up j _ hj
    rw [p0] at a
    rw [pL] at c
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have := dist_triangle4 x (p i) (p j) y
    push_cast at a
    linarith
  refine ⟨p, l.length, hlen, p0, pL, fun i hi j hj ↦ ?_⟩
  rcases le_total i j with h | h
  · exact key i j h hj
  · rw [dist_comm, abs_sub_comm]; exact key j i h hi

variable {P Q} in
theorem submetry_wm {π : G →* H} (hπ : ∀ i, π (P.val i) = Q.val i) :
    @Submetry G H _ _ (Assembly.wm P) (Assembly.wm Q) π := by
  let := Assembly.wm P
  let := Assembly.wm Q
  have hG : ∀ x y : G, dist x y = P.wordLength (x⁻¹ * y) := wm_dist P
  have hH : ∀ x y : H, dist x y = Q.wordLength (x⁻¹ * y) := wm_dist Q
  have hw : ∀ l, π (P.wordProd l) = Q.wordProd l := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨i, _ | _⟩ := a <;> simp [Group.Generators.wordProd_cons, ih, hπ]
  have hlip : ∀ x y : G, dist (π x) (π y) ≤ dist x y := fun x y ↦ by
    rw [hG, hH, ← map_inv, ← map_mul]
    obtain ⟨l, hl, e⟩ := P.exists_isGeodesic (x⁻¹ * y)
    rw [← e, hw, hl.eq]
    exact Nat.cast_le.2 (Q.wordLength_wordProd_le l)
  refine ⟨fun a x y ↦ ?_, hlip, fun x b ↦ ?_⟩
  · rw [hG, hG]; congr 2; group
  · obtain ⟨l, hl, e⟩ := Q.exists_isGeodesic ((π x)⁻¹ * b)
    have hf : π (x * P.wordProd l) = b := by rw [map_mul, hw, e, mul_inv_cancel_left]
    refine ⟨_, hf, le_antisymm ?_ ?_⟩
    · rw [hG, hH, inv_mul_cancel_left, ← e, hl.eq]
      exact Nat.cast_le.2 (P.wordLength_wordProd_le l)
    · have := hlip x (x * P.wordProd l)
      rwa [hf] at this

end Words

/-! ## The steps -/

theorem scale_top {d : ℕ → ℝ} {ω : Ultrafilter ℕ} (h : Tendsto d atTop atTop)
    (hω : (ω : Filter ℕ) ≤ cofinite) : Tendsto d (ω : Filter ℕ) atTop :=
  h.mono_left (Nat.cofinite_eq_atTop ▸ hω)

/-- Existence of the cone. -/
theorem coneExists : Assembly.ConeExists := fun G _ _ d _ h0 ↦ ⟨model (G := G) ⟨d, h0⟩⟩

/-- The cone is a real tree. -/
theorem coneIsTree : Assembly.ConeIsTree := by
  intro G _ P d ω h0 ht hω M h4
  let := Assembly.wm P
  refine ⟨fun x y ↦ ?_, h4⟩
  obtain ⟨e, he⟩ := model_unique (⟨d, h0⟩ : Scale ω) M
  obtain ⟨γ, g0, g1, hg⟩ := geodesic (s := ⟨d, h0⟩) (scale_top ht hω) (discreteGeodesic_wm P)
    (e x) (e y)
  rw [he] at g1 hg
  refine ⟨fun t ↦ e.symm (γ t), by simp [g0], by simp [g1], fun s hs t ht ↦ ?_⟩
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  exact hg s hs t ht

/-- The cone of the central extension is a product. -/
theorem coneProduct : Assembly.ConeProduct := by
  intro G H _ _ P Q π hπ hc d ω h0 ht hω MG MH MN hT
  let := Assembly.wm P
  let := Assembly.wm Q
  let s : Scale ω := ⟨d, h0⟩
  obtain ⟨eG, hG⟩ := model_unique s MG
  obtain ⟨eH, hH⟩ := model_unique s MH
  obtain ⟨eN, hN⟩ := model_unique s MN
  have h4 : FourPoints (ConeSpace H s) := fun x y z w ↦ by
    have := hT.2 (eH.symm x) (eH.symm y) (eH.symm z) (eH.symm w)
    simpa only [← hH, Equiv.apply_symm_apply] using this
  obtain ⟨f, hf⟩ := product (submetry_wm hπ) hc (s := s) (scale_top ht hω) (discreteGeodesic_wm P) h4
  refine ⟨(eG.trans f).trans (.prodCongr eH.symm eN.symm), 3, by norm_num, fun x y ↦ ?_⟩
  obtain ⟨a, b⟩ := hf (eG x) (eG y)
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map]
  rw [← hH, ← hN]
  simp only [Equiv.apply_symm_apply]
  rw [hG] at a b
  exact ⟨a, b.trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

/-- The four-point condition passes to the cone. -/
theorem fourPointLimit : Assembly.FourPointLimit := by
  intro G _ P d ω h0 e he h M x y z w
  let := Assembly.wm P
  have hd : ∀ x y : G, dist x y = P.wordLength (x⁻¹ * y) := wm_dist P
  have h1 : ∀ x : G, dist x 1 = P.wordLength x := fun x ↦ by
    rw [hd, mul_one, P.wordLength_inv]
  obtain ⟨E, hE⟩ := model_unique (⟨d, h0⟩ : Scale ω) M
  have := fourPoints (G := G) (s := ⟨d, h0⟩) (fun C _ ε hε ↦ by
    filter_upwards [h C, he.eventually_le_const hε] with n hn hen x y z w hx hy hz hw
    rw [h1] at hx hy hz hw
    have := hn x y z w hx hy hz hw
    simp only [hd]
    exact this.trans (add_le_add_right ((div_le_iff₀ (h0 n)).1 hen) _)) (E x) (E y) (E z) (E w)
  simpa only [hE] using this

/-- If the word length is unbounded, every cone has more than one point. -/
theorem nontrivial_wm {G : Type} [Group G] (P : Group.Generators G (Fin 2)) {d : ℕ → ℝ}
    {ω : Ultrafilter ℕ} (h0 : ∀ n, 0 < d n) (ht : Tendsto d atTop atTop)
    (hω : (ω : Filter ℕ) ≤ cofinite) (h : ∀ n : ℕ, ∃ g : G, n ≤ P.wordLength g)
    (M : Assembly.WCone P d ω) :
    Nontrivial (@ConeModel.Carrier G _ (Assembly.wm P) d ω M) := by
  let : MetricSpace G := Assembly.wm P
  obtain ⟨E, -⟩ := model_unique (⟨d, h0⟩ : Scale ω) M
  have : Nontrivial (ConeSpace G (⟨d, h0⟩ : Scale ω)) := nontrivial (scale_top ht hω) fun n ↦ by
    obtain ⟨g, hg⟩ := h n
    obtain ⟨p, L, hL, p0, -, hp⟩ := discreteGeodesic_wm P 1 g
    have hn : n ≤ L := by
      have e : dist (1 : G) g = P.wordLength g := by
        change (Assembly.wm P).dist 1 g = _
        rw [wm_dist, inv_one, one_mul]
      rw [e] at hL
      exact hg.trans (Nat.cast_injective (R := ℝ) hL).le
    refine ⟨p n, ?_⟩
    have := hp n hn 0 (Nat.zero_le _)
    rwa [p0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at this
  exact E.nontrivial

end Cone

end LacunaryHyperbolic
