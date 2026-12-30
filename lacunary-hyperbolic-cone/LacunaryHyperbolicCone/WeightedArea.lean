/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.FoxBoundary

@[expose] public section

/-!
# Weighted homological area

A linear isoperimetric inequality for signed combinations of cells of a `CellSystem`, where each
cell is weighted by its length, and its consequence for the charges of a classical C'(1/24) family.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace CellGeometry
open Finset

section Net
variable {G S : Type} [Group G] (s : S → G)

theorem abs_net_nodup {e : G × S} {x : G} {w} (h : (edges s x w).Nodup)
    (he : e ∈ edges s x w) : |net s e x w| = 1 := by
  induction w generalizing x with
  | nil => simp at he
  | cons a t ih =>
    simp only [edges_cons, List.nodup_cons, List.mem_cons] at h he
    by_cases hx : edgeOf s x a = e
    · subst hx
      simp only [net, net_of_notMem s h.1, ite_true]
      split_ifs <;> simp
    · have := ih h.2 (he.resolve_left (Ne.symm hx))
      simpa [net, hx] using this

/-- The norm of the boundary of a walk is at most its length. -/
theorem sum_net_le (T : Finset (G × S)) (x : G) (w) :
    ∑ e ∈ T, |net s e x w| ≤ (w.length : ℤ) := by
  classical
  induction w generalizing x with
  | nil => simp [net]
  | cons a t ih =>
    have h1 : ∀ e ∈ T, |net s e x (a :: t)| ≤
        (if edgeOf s x a = e then 1 else 0) + |net s e (x * lv s a) t| := by
      intro e _
      rw [net]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      split_ifs <;> simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, List.length_cons, Nat.cast_succ, add_comm]
    refine add_le_add (ih _) ?_
    split_ifs <;> simp
end Net

namespace CellSystem
variable {G S : Type} [Group G] {s : S → G} (K : CellSystem s)

/-- A vertex of minimal height. -/
theorem exists_base (c : K.I) : ∃ p, ∀ k, len s (K.v c p) ≤ len s (K.v c k) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (univ : Finset (ZMod (K.ρ c)))
    (fun k ↦ len s (K.v c k)) ⟨0, mem_univ _⟩
  exact ⟨p, fun k ↦ hp k (mem_univ _)⟩

def base (c : K.I) : ZMod (K.ρ c) := (K.exists_base c).choose
theorem base_le (c : K.I) (k) : len s (K.v c (K.base c)) ≤ len s (K.v c k) :=
  (K.exists_base c).choose_spec k

/-- The weight that orders the cells. -/
def Phi (c : K.I) : ℕ := 24 * len s (K.v c (K.base c)) + K.ρ c

/-- Every geodesic enters the cell near its base, and the rest of it stays in the cell. -/
theorem entry_near (c : K.I) (i) (γ) (hγ : Geo s γ) (hev : ev s γ = K.v c i) :
    ∃ u t j, γ = u ++ t ∧ K.v c j = ev s u ∧
      24 * len s ((K.v c (K.base c))⁻¹ * K.v c j) < K.ρ c ∧
      ∀ t₁ t₂, t = t₁ ++ t₂ → ∃ k, K.v c k = ev s u * ev s t₁ := by
  obtain ⟨u, t, rfl, ⟨j, hj⟩, hu⟩ := K.entry c i γ hev
  obtain ⟨β, hβe, hβ, hβl⟩ := exists_geo K.gen (K.v c (K.base c))
  obtain ⟨u', t', rfl, ⟨j', hj'⟩, hu'⟩ := K.entry c _ β hβe
  have ht' : t' = [] := by
    have h1 := K.base_le c j'
    rw [hj', hβ.left.len_eq, ← hβl, List.length_append] at h1
    exact List.length_eq_zero_iff.mp (by omega)
  subst ht'
  refine ⟨u, t, j, rfl, hj, ?_, ?_⟩
  · exact K.lemB c _ u' u 1 1 _ _ le_rfl hβ.left hγ.left (by simpa using hβe)
      (by simp [hj]) hu' hu (.inl rfl)
  · intro t₁ t₂ h
    obtain ⟨k, hk⟩ := K.conv c j i t hγ.right (by rw [hj, ← hev, ev_append]) t₁ t₂ h
    exact ⟨k, by rw [hk, hj]⟩

/-- The vertices shared with cells of no larger weight are close to the base. -/
theorem shared_near (c c' : K.I) (hne : c ≠ c') (hΦ : K.Phi c' ≤ K.Phi c) (i i')
    (h : K.v c i = K.v c' i') :
    24 * len s ((K.v c (K.base c))⁻¹ * K.v c i) < 3 * K.ρ c := by
  obtain ⟨γ, he, hγ, -⟩ := exists_geo K.gen (K.v c i)
  obtain ⟨u, t, j, h1, h2, h3, h4⟩ := K.entry_near c i γ hγ he
  obtain ⟨u', t', j', h1', h2', h3', h4'⟩ := K.entry_near c' i' γ hγ (he.trans h)
  have gu : Geo s u := by rw [h1] at hγ; exact hγ.left
  have gt : Geo s t := by rw [h1] at hγ; exact hγ.right
  have gu' : Geo s u' := by rw [h1'] at hγ; exact hγ.left
  have gt' : Geo s t' := by rw [h1'] at hγ; exact hγ.right
  have et : (K.v c j)⁻¹ * K.v c i = ev s t := by rw [h2, ← he, h1, ev_append]; group
  have hl := congrArg List.length (h1.symm.trans h1')
  simp only [List.length_append] at hl
  have d1 := len_mul K.gen ((K.v c (K.base c))⁻¹ * K.v c j) ((K.v c j)⁻¹ * K.v c i)
  rw [show (K.v c (K.base c))⁻¹ * K.v c j * ((K.v c j)⁻¹ * K.v c i) =
    (K.v c (K.base c))⁻¹ * K.v c i by group, et, gt.len_eq] at d1
  rcases le_total t.length t'.length with hle | hle
  · -- the arc in c is also in c'
    obtain ⟨r, hr⟩ : u' <+: u := List.prefix_of_prefix_length_le
      (h1' ▸ List.prefix_append u' t') (h1 ▸ List.prefix_append u t) (by omega)
    have ht' : t' = r ++ t := by
      have : u' ++ t' = u' ++ (r ++ t) := by rw [← List.append_assoc, hr, ← h1, ← h1']
      exact List.append_cancel_left this
    obtain ⟨k', hk'⟩ := h4' r t ht'
    have hp := K.piece c c' hne j i k' i' (by rw [h2, hk', ← ev_append, hr]) h
    rw [et, gt.len_eq] at hp
    omega
  · obtain ⟨r, hr⟩ : u <+: u' := List.prefix_of_prefix_length_le
      (h1 ▸ List.prefix_append u t) (h1' ▸ List.prefix_append u' t') (by omega)
    have ht : t = r ++ t' := by
      have : u ++ t = u ++ (r ++ t') := by rw [← List.append_assoc, hr, ← h1', ← h1]
      exact List.append_cancel_left this
    obtain ⟨k, hk⟩ := h4 r t' ht
    have hk2 : K.v c k = ev s u' := by rw [hk, ← ev_append, hr]
    have hp := K.piece c c' hne k i j' i' (by rw [hk2, h2']) h
    have et' : (K.v c k)⁻¹ * K.v c i = ev s t' := by rw [hk2, ← he, h1', ev_append]; group
    rw [et', gt'.len_eq] at hp
    have d2 := len_mul K.gen (K.v c' (K.base c')) ((K.v c' (K.base c'))⁻¹ * K.v c' j')
    rw [mul_inv_cancel_left, h2', gu'.len_eq, ← h2'] at d2
    have d3 := K.base_le c j
    rw [h2, gu.len_eq] at d3
    unfold Phi at hΦ
    omega

/-- Boundary of a combination of cells, evaluated at an edge. -/
def bdy (a : K.I →₀ ℤ) (e : G × S) : ℤ :=
  a.sum fun c m ↦ m * net s e (K.v c 0) (K.fw c 0 (K.ρ c))

def weight (a : K.I →₀ ℤ) : ℤ := a.sum fun c m ↦ |m| * K.ρ c

theorem mem_cyc (c : K.I) (e) :
    e ∈ edges s (K.v c 0) (K.fw c 0 (K.ρ c)) ↔ ∃ i, K.ce c i = e := by
  rw [fw_edges, List.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.val, List.mem_range.mpr (ZMod.val_lt i), by simp⟩

/-- Linear weighted area, homological version. -/
theorem area (T : Finset (G × S)) : ∀ (n : ℕ) (a : K.I →₀ ℤ), a.support.card ≤ n →
    (∀ c ∈ a.support, ∀ i, K.ce c i ∈ T) →
    10 * K.weight a ≤ 24 * ∑ e ∈ T, |K.bdy a e| := by
  classical
  intro n
  induction n with
  | zero =>
    intro a ha _
    have : a = 0 := by simpa using ha
    subst this; simp [weight, bdy]
  | succ n ih =>
    intro a ha hT
    by_cases h0 : a = 0
    · subst h0; simp [weight, bdy]
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image a.support K.Phi
      (Finsupp.support_nonempty_iff.mpr h0)
    set a' := a.erase c with ha'
    have hsupp : a'.support = a.support.erase c := Finsupp.support_erase
    have ih' := ih a' (by rw [hsupp, Finset.card_erase_of_mem hc]; omega)
      (fun d hd ↦ hT d (by rw [hsupp] at hd; exact Finset.mem_of_mem_erase hd))
    have split : ∀ f : K.I → ℤ → ℤ, a.sum f = f c (a c) + a'.sum f := fun f ↦
      (Finsupp.add_sum_erase a c f hc).symm
    have hw : K.weight a = |a c| * K.ρ c + K.weight a' := split _
    have hb : ∀ e, K.bdy a e =
        a c * net s e (K.v c 0) (K.fw c 0 (K.ρ c)) + K.bdy a' e := fun e ↦ split _
    let sh : ZMod (K.ρ c) → Prop := fun i ↦ ∃ d ∈ a'.support, ∃ j, K.ce d j = K.ce c i
    -- shared edges
    have hsh : 24 * (univ.filter sh).card ≤ 7 * K.ρ c := by
      have hρ := K.hρ c
      set r : ℕ := (3 * K.ρ c - 1) / 24
      have key : ∀ i ∈ univ.filter sh, (i - K.base c).valMinAbs ∈ Finset.Icc (-(r : ℤ)) r := by
        intro i hi
        obtain ⟨d, hd, j, hj⟩ := (Finset.mem_filter.mp hi).2
        rw [hsupp, Finset.mem_erase] at hd
        obtain ⟨⟨k, hk⟩, -⟩ := K.ce_common hj.symm
        have h1 := K.shared_near c d (Ne.symm hd.1) (hmax d hd.2) i k hk
        rw [K.dist] at h1
        rw [Finset.mem_Icc]; omega
      have hc' := Finset.card_le_card_of_injOn (fun i ↦ (i - K.base c).valMinAbs) key
        (fun i _ j _ h ↦ sub_left_injective (ZMod.injective_valMinAbs h))
      rw [Int.card_Icc] at hc'
      omega
    -- gain for each edge
    let w : ZMod (K.ρ c) → ℤ := fun i ↦ if sh i then -1 else 1
    have hpt : ∀ i, |K.bdy a' (K.ce c i)| + |a c| * w i ≤ |K.bdy a (K.ce c i)| := by
      intro i
      have h1 := abs_net_nodup s (K.fw_nodup c 0 _ le_rfl) ((K.mem_cyc c _).mpr ⟨i, rfl⟩)
      have h2 : |a c * net s (K.ce c i) (K.v c 0) (K.fw c 0 (K.ρ c))| = |a c| := by
        rw [abs_mul, h1, mul_one]
      rw [hb]
      by_cases hs : sh i
      · simp only [w, ite_eq_left hs]
        have := abs_sub_abs_le_abs_sub (K.bdy a' (K.ce c i))
          (-(a c * net s (K.ce c i) (K.v c 0) (K.fw c 0 (K.ρ c))))
        rw [abs_neg, h2, sub_neg_eq_add, add_comm (K.bdy a' _)] at this
        linarith
      · simp only [w, ite_eq_right hs]
        have : K.bdy a' (K.ce c i) = 0 := by
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          dsimp only
          rw [net_of_notMem, mul_zero]
          intro hm
          obtain ⟨j, hj⟩ := (K.mem_cyc d _).mp hm
          exact hs ⟨d, hd, j, hj⟩
        rw [this, add_zero, h2]; simp
    have hoff : ∀ e, (∀ i, K.ce c i ≠ e) → K.bdy a e = K.bdy a' e := by
      intro e he
      rw [hb, net_of_notMem, mul_zero, zero_add]
      intro hm
      obtain ⟨i, hi⟩ := (K.mem_cyc c _).mp hm
      exact he i hi
    let C : Finset (G × S) := univ.image (K.ce c)
    have hCT : C ⊆ T := by
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      exact hT c hc i
    have sC : ∀ f : G × S → ℤ, ∑ e ∈ C, f e = ∑ i, f (K.ce c i) := fun f ↦
      Finset.sum_image fun i _ j _ h ↦ K.ce_inj c h
    have hsum : ∑ e ∈ T, |K.bdy a' e| + |a c| * ∑ i, w i ≤ ∑ e ∈ T, |K.bdy a e| := by
      rw [← Finset.sum_sdiff hCT, ← Finset.sum_sdiff hCT (f := fun e ↦ |K.bdy a e|), sC, sC]
      have e1 : ∑ e ∈ T \ C, |K.bdy a e| = ∑ e ∈ T \ C, |K.bdy a' e| := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [hoff e]
        intro i hi
        exact (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨i, mem_univ _, hi⟩)
      have e2 := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hpt i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at e2
      linarith
    have hws : ∑ i, w i = (K.ρ c : ℤ) - 2 * (univ.filter sh).card := by
      have h1 : ∀ i, w i = 1 - 2 * (if sh i then 1 else 0) := by
        intro i; simp only [w]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_boole]
      simp [ZMod.card]
    have hwl : 10 * (K.ρ c : ℤ) ≤ 24 * ∑ i, w i := by
      rw [hws]
      have : (24 : ℤ) * (univ.filter sh).card ≤ 7 * K.ρ c := by exact_mod_cast hsh
      linarith
    have := mul_le_mul_of_nonneg_left hwl (abs_nonneg (a c))
    rw [hw]
    nlinarith [this, ih', hsum]

end CellSystem

/-! ### Consequence for the charges -/
open Relators Charges Group

variable {R : ℕ → Word} (hR : ClassicalData R)

theorem bdy_tr (w : Cells (FreeGroup (Fin 2))) (V : Word)
    (h : bd (R := R) w = FreeGroup.mk V) (e) :
    (cells hR).bdy (tr hR w).toAdd e = net (sg hR) e 1 V := by
  have h1 := fox_bd hR e w
  rw [h, fox_mk] at h1
  rw [h1]
  refine Finsupp.sum_congr fun c _ ↦ ?_
  have hw : (cells hR).fw c (0 : ZMod (rho R c.2)) (rho R c.2) = R c.2 := fw_rel hR c
  have hz : (cells hR).v c (0 : ZMod (rho R c.2)) = c.1 := cv_zero hR c
  exact congrArg₂ (fun a b ↦ (tr hR w).toAdd c * net (sg hR) e a b) hz hw

/-- Weighted area: the total weight of the cells of any formal product, counted with sign in H. -/
theorem weight_le (w : Cells (FreeGroup (Fin 2))) (V : Word)
    (h : bd (R := R) w = FreeGroup.mk V) :
    10 * (tr hR w).toAdd.sum (fun c m ↦ |m| * (rho R c.2 : ℤ)) ≤ 24 * (V.length : ℤ) := by
  classical
  let K := cells hR
  let a : K.I →₀ ℤ := (tr hR w).toAdd
  let T : Finset (HH hR × Fin 2) :=
    a.support.biUnion fun c ↦ (univ : Finset (ZMod (K.ρ c))).image (K.ce c)
  have h1 := K.area T a.support.card a le_rfl (fun c hc i ↦
    Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
  have h2 : ∑ e ∈ T, |K.bdy a e| ≤ (V.length : ℤ) := by
    refine le_trans (le_of_eq ?_) (sum_net_le (sg hR) T 1 V)
    exact Finset.sum_congr rfl fun e _ ↦ congrArg abs (bdy_tr hR w V h e)
  have h3 : 10 * K.weight a ≤ 24 * (V.length : ℤ) := by linarith
  exact h3

include hR in
/-- The charge of each relator, weighted by its length, is linear in the boundary. -/
theorem charge_le (n : ℕ) (w : Cells (FreeGroup (Fin 2))) (V : Word)
    (h : bd (R := R) w = FreeGroup.mk V) :
    10 * (|(charge n w).toAdd| * (rho R n : ℤ)) ≤ 24 * (V.length : ℤ) := by
  classical
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (weight_le hR w V h)
  let F : ((HH hR × ℕ) →₀ ℤ) →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun c : HH hR × ℕ ↦ if n = c.2 then 1 else 0
  have hf : charge n = (AddMonoidHom.toMultiplicative F.toAddMonoidHom).comp (tr hR) := by
    ext ⟨g, m⟩
    simp [charge, tr, F]
  have hc : (charge n w).toAdd = (tr hR w).toAdd.sum fun c m ↦ m * (if n = c.2 then 1 else 0) := by
    rw [hf]; simp [F, Finsupp.linearCombination_apply]
  rw [hc, Finsupp.sum, Finsupp.sum]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  split_ifs with hn
  · rw [hn]; simp
  · simp only [mul_zero, abs_zero, zero_mul]; positivity

end CellGeometry

end LacunaryHyperbolic
