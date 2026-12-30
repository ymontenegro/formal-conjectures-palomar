/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Cayley graphs with cells

`CellSystem` collects the unsigned facts about a Cayley graph with cells that the proof needs:
closed reduced words contain more than half of a cell (Greendlinger's lemma), distinct cells share
short arcs, and arcs of at most half a cell are geodesic. `CayleyCells.lean` proves them for a
classical C'(1/24) family. This file derives how geodesics enter and leave a cell.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace CellGeometry
open Finset

variable {G S : Type} [Group G] (s : S → G)

def lv (a : S × Bool) : G := if a.2 then s a.1 else (s a.1)⁻¹

def ev (w : List (S × Bool)) : G := (w.map (lv s)).prod

@[simp] theorem ev_nil : ev s [] = 1 := rfl
@[simp] theorem ev_cons (a : S × Bool) (w) : ev s (a :: w) = lv s a * ev s w := by simp [ev]
@[simp] theorem ev_append (u w) : ev s (u ++ w) = ev s u * ev s w := by simp [ev]

theorem lv_not (a : S × Bool) : lv s (a.1, !a.2) = (lv s a)⁻¹ := by
  rcases a with ⟨x, _ | _⟩ <;> simp [lv]

@[simp] theorem ev_invRev (w) : ev s (FreeGroup.invRev w) = (ev s w)⁻¹ := by
  induction w with
  | nil => simp [FreeGroup.invRev]
  | cons a t ih =>
    have : FreeGroup.invRev (a :: t) = FreeGroup.invRev t ++ [(a.1, !a.2)] := by
      simp [FreeGroup.invRev]
    rw [this, ev_append, ih]; simp [lv_not]

/-- Labelled edge with its canonical orientation. -/
def edgeOf (x : G) (a : S × Bool) : G × S :=
  if a.2 then (x, a.1) else (x * (s a.1)⁻¹, a.1)

def tgt (e : G × S) : G := e.1 * s e.2

theorem edgeOf_ends (x : G) (a : S × Bool) :
    (x = (edgeOf s x a).1 ∧ x * lv s a = tgt s (edgeOf s x a)) ∨
    (x = tgt s (edgeOf s x a) ∧ x * lv s a = (edgeOf s x a).1) := by
  rcases a with ⟨y, _ | _⟩ <;> simp [edgeOf, lv, tgt]

theorem edgeOf_eq {x y : G} {a b : S × Bool} (h : edgeOf s x a = edgeOf s y b) :
    (x = y ∧ x * lv s a = y * lv s b) ∨ (x = y * lv s b ∧ x * lv s a = y) := by
  have h1 := edgeOf_ends s x a
  have h2 := edgeOf_ends s y b
  rw [h] at h1
  rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h2 with ⟨p', q'⟩ | ⟨p', q'⟩
  · exact .inl ⟨p.trans p'.symm, q.trans q'.symm⟩
  · exact .inr ⟨p.trans q'.symm, q.trans p'.symm⟩
  · exact .inr ⟨p.trans q'.symm, q.trans p'.symm⟩
  · exact .inl ⟨p.trans p'.symm, q.trans q'.symm⟩

theorem edgeOf_inv (x : G) (a : S × Bool) :
    edgeOf s (x * lv s a) (a.1, !a.2) = edgeOf s x a := by
  rcases a with ⟨y, _ | _⟩ <;> simp [edgeOf, lv]

def edges : G → List (S × Bool) → List (G × S)
  | _, [] => []
  | x, a :: t => edgeOf s x a :: edges (x * lv s a) t

@[simp] theorem edges_nil (x : G) : edges s x [] = [] := rfl
@[simp] theorem edges_cons (x : G) (a t) :
    edges s x (a :: t) = edgeOf s x a :: edges s (x * lv s a) t := rfl

theorem edges_append (x : G) (u w) :
    edges s x (u ++ w) = edges s x u ++ edges s (x * ev s u) w := by
  induction u generalizing x with
  | nil => simp
  | cons a t ih => simp [ih, mul_assoc]

@[simp] theorem edges_length (x : G) (w) : (edges s x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem edges_invRev (x : G) (w) :
    edges s (x * ev s w) (FreeGroup.invRev w) = (edges s x w).reverse := by
  induction w generalizing x with
  | nil => simp [FreeGroup.invRev]
  | cons a t ih =>
    have h : FreeGroup.invRev (a :: t) = FreeGroup.invRev t ++ [(a.1, !a.2)] := by
      simp [FreeGroup.invRev]
    rw [h, edges_append, ev_cons, ← mul_assoc, ih]
    simp [edgeOf_inv]

open Classical in
/-- Signed coefficient of an edge in a walk (Fox calculus). -/
def net (e : G × S) : G → List (S × Bool) → ℤ
  | _, [] => 0
  | x, a :: t => (if edgeOf s x a = e then (if a.2 then 1 else -1) else 0) +
      net e (x * lv s a) t

theorem net_append (e : G × S) (x : G) (u w) :
    net s e x (u ++ w) = net s e x u + net s e (x * ev s u) w := by
  induction u generalizing x with
  | nil => simp [net]
  | cons a t ih => simp [net, ih, mul_assoc, add_assoc]

theorem net_of_notMem {e : G × S} {x : G} {w} (h : e ∉ edges s x w) : net s e x w = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [edges_cons, List.mem_cons, not_or] at h
    simp [net, ih h.2, Ne.symm h.1]

theorem net_of_nodup {e : G × S} {x : G} {w} (h : (edges s x w).Nodup)
    (he : e ∈ edges s x w) : net s e x w ≠ 0 := by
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

theorem ev_step {u w : List (S × Bool)} (h : FreeGroup.Red.Step u w) : ev s u = ev s w := by
  rcases h with @⟨L₁, L₂, y, b⟩
  have := lv_not s (y, b)
  simp only at this
  simp only [ev_append, ev_cons, this, mul_inv_cancel_left]

theorem net_step (e : G × S) (x : G) {u w : List (S × Bool)}
    (h : FreeGroup.Red.Step u w) : net s e x u = net s e x w := by
  rcases h with @⟨L₁, L₂, y, b⟩
  have h1 : lv s (y, !b) = (lv s (y, b))⁻¹ := lv_not s (y, b)
  have h2 : edgeOf s (x * ev s L₁ * lv s (y, b)) (y, !b) = edgeOf s (x * ev s L₁) (y, b) :=
    edgeOf_inv s _ (y, b)
  rw [net_append, net_append]
  congr 1
  rw [net, net, h1, h2, mul_inv_cancel_right]
  cases b <;> split_ifs <;> simp_all

theorem ev_red {u w : List (S × Bool)} (h : FreeGroup.Red u w) : ev s u = ev s w := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (ev_step s h)

theorem net_red (e : G × S) (x : G) {u w : List (S × Bool)}
    (h : FreeGroup.Red u w) : net s e x u = net s e x w := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (net_step s e x h)

theorem ev_mk {u w : List (S × Bool)} (h : FreeGroup.mk u = FreeGroup.mk w) :
    ev s u = ev s w := by
  obtain ⟨c, h1, h2⟩ := FreeGroup.Red.exact.mp h
  rw [ev_red s h1, ev_red s h2]

theorem net_mk (e : G × S) (x : G) {u w : List (S × Bool)}
    (h : FreeGroup.mk u = FreeGroup.mk w) : net s e x u = net s e x w := by
  obtain ⟨c, h1, h2⟩ := FreeGroup.Red.exact.mp h
  rw [net_red s e x h1, net_red s e x h2]

/-- Geodesic word. -/
def Geo (w : List (S × Bool)) : Prop := ∀ w', ev s w' = ev s w → w.length ≤ w'.length

theorem Geo.left {u w} (h : Geo s (u ++ w)) : Geo s u := fun w' hw ↦ by
  have := h (w' ++ w) (by simp [hw]); simpa using this

theorem Geo.right {u w} (h : Geo s (u ++ w)) : Geo s w := fun w' hw ↦ by
  have := h (u ++ w') (by simp [hw]); simpa using this

def len (g : G) : ℕ := sInf {n | ∃ w, ev s w = g ∧ w.length = n}

theorem len_le (w) : len s (ev s w) ≤ w.length := Nat.sInf_le ⟨w, rfl, rfl⟩

theorem Geo.len_eq {w} (h : Geo s w) : len s (ev s w) = w.length := by
  refine le_antisymm (len_le s w) (le_csInf ⟨_, w, rfl, rfl⟩ ?_)
  rintro _ ⟨w', hw, rfl⟩; exact h w' hw

theorem last_split (Q : G × S → Prop) (x : G) (w) (h : ∃ e ∈ edges s x w, Q e) :
    ∃ u a t, w = u ++ a :: t ∧ Q (edgeOf s (x * ev s u) a) ∧
      ∀ e ∈ edges s (x * ev s u * lv s a) t, ¬ Q e := by
  induction w generalizing x with
  | nil => simp at h
  | cons a t ih =>
    by_cases ht : ∃ e ∈ edges s (x * lv s a) t, Q e
    · obtain ⟨u, b, t', rfl, hb, ht'⟩ := ih _ ht
      exact ⟨a :: u, b, t', rfl, by simpa [mul_assoc] using hb,
        by simpa [mul_assoc] using ht'⟩
    · push Not at ht
      refine ⟨[], a, t, rfl, ?_, by simpa using ht⟩
      obtain ⟨e, he, hQ⟩ := h
      rcases List.mem_cons.mp he with rfl | he
      · simpa using hQ
      · exact absurd hQ (ht e he)

theorem first_split (Q : G × S → Prop) (x : G) (w) (h : ∃ e ∈ edges s x w, Q e) :
    ∃ u a t, w = u ++ a :: t ∧ Q (edgeOf s (x * ev s u) a) ∧ ∀ e ∈ edges s x u, ¬ Q e := by
  induction w generalizing x with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : Q (edgeOf s x a)
    · exact ⟨[], a, t, rfl, by simpa using ha, by simp⟩
    · obtain ⟨u, b, t', rfl, hb, hu⟩ := ih (x * lv s a) (by simpa [ha] using h)
      exact ⟨a :: u, b, t', rfl, by simpa [mul_assoc] using hb, by simpa [ha] using hu⟩

theorem vertex_split (Q : G → Prop) (x : G) (w) (h : Q (x * ev s w)) :
    ∃ u t, w = u ++ t ∧ Q (x * ev s u) ∧
      ∀ e ∈ edges s x u, ¬ (Q e.1 ∧ Q (tgt s e)) := by
  induction w generalizing x with
  | nil => exact ⟨[], [], rfl, h, by simp⟩
  | cons a t ih =>
    by_cases hx : Q x
    · exact ⟨[], a :: t, rfl, by simpa using hx, by simp⟩
    · obtain ⟨u, t', rfl, hu, he⟩ := ih (x * lv s a) (by simpa [mul_assoc] using h)
      refine ⟨a :: u, t', rfl, by simpa [mul_assoc] using hu, ?_⟩
      intro e hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rcases edgeOf_ends s x a with h | h
        · exact fun hq ↦ hx (h.1 ▸ hq.1)
        · exact fun hq ↦ hx (h.1 ▸ hq.2)
      · exact he e hm

/-- Cells in a Cayley graph, with the three unsigned facts that are needed. -/
structure CellSystem where
  I : Type
  ρ : I → ℕ
  hρ : ∀ c, 25 ≤ ρ c
  v : ∀ c, ZMod (ρ c) → G
  l : ∀ c, ZMod (ρ c) → S × Bool
  step : ∀ c i, v c (i + 1) = v c i * lv s (l c i)
  gen : ∀ g : G, ∃ w, ev s w = g
  dist : ∀ c i j, len s ((v c i)⁻¹ * v c j) = (j - i).valMinAbs.natAbs
  conv : ∀ c i j w, Geo s w → v c i * ev s w = v c j →
    ∀ w₁ w₂, w = w₁ ++ w₂ → ∃ k, v c k = v c i * ev s w₁
  piece : ∀ c c', c ≠ c' → ∀ i j i' j', v c i = v c' i' → v c j = v c' j' →
    24 * len s ((v c i)⁻¹ * v c j) < ρ c
  green : ∀ x w, ev s w = 1 → FreeGroup.mk w ≠ 1 →
    ∃ c, 20 * ρ c ≤ 24 * Set.ncard {i | edgeOf s (v c i) (l c i) ∈ edges s x w}

variable {s}

theorem exists_geo (hgen : ∀ g : G, ∃ w, ev s w = g) (g : G) :
    ∃ w, ev s w = g ∧ Geo s w ∧ w.length = len s g := by
  obtain ⟨w₀, h₀⟩ := hgen g
  obtain ⟨w, hw, hl⟩ : len s g ∈ {n | ∃ w, ev s w = g ∧ w.length = n} :=
    Nat.sInf_mem ⟨_, w₀, h₀, rfl⟩
  refine ⟨w, hw, fun w' h' ↦ ?_, hl⟩
  rw [hl, ← hw, ← h']; exact len_le s w'

theorem len_mul (hgen : ∀ g : G, ∃ w, ev s w = g) (g h : G) :
    len s (g * h) ≤ len s g + len s h := by
  obtain ⟨u, rfl, -, hu⟩ := exists_geo hgen g
  obtain ⟨w, rfl, -, hw⟩ := exists_geo hgen h
  rw [← hu, ← hw, ← ev_append, ← List.length_append]; exact len_le s _

theorem len_inv_le (hgen : ∀ g : G, ∃ w, ev s w = g) (g : G) : len s g⁻¹ ≤ len s g := by
  obtain ⟨u, rfl, -, hu⟩ := exists_geo hgen g
  rw [← hu, ← ev_invRev]; simpa using len_le s (FreeGroup.invRev u)

theorem len_inv (hgen : ∀ g : G, ∃ w, ev s w = g) (g : G) : len s g⁻¹ = len s g :=
  le_antisymm (len_inv_le hgen g) (by simpa using len_inv_le hgen g⁻¹)

namespace CellSystem
variable (K : CellSystem s)

instance (c : K.I) : NeZero (K.ρ c) := ⟨by have := K.hρ c; omega⟩

def ce (c : K.I) (i : ZMod (K.ρ c)) : G × S := edgeOf s (K.v c i) (K.l c i)

theorem v_inj (c : K.I) : Function.Injective (K.v c) := by
  intro i j h
  have h1 := K.dist c i j
  rw [h, inv_mul_cancel] at h1
  have h0 : len s (1 : G) = 0 := Nat.le_zero.mp (by simpa using len_le s [])
  rw [h0] at h1
  have : (j - i).valMinAbs = 0 := Int.natAbs_eq_zero.mp h1.symm
  exact (sub_eq_zero.mp ((ZMod.valMinAbs_eq_zero _).mp this)).symm

theorem ce_common {c c' : K.I} {i j} (h : K.ce c i = K.ce c' j) :
    (∃ k, K.v c i = K.v c' k) ∧ ∃ k, K.v c (i + 1) = K.v c' k := by
  rcases edgeOf_eq s h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨j, h1⟩, ⟨j + 1, by rw [K.step, K.step, h2]⟩⟩
  · exact ⟨⟨j + 1, by rw [K.step, h1]⟩, ⟨j, by rw [K.step, h2]⟩⟩

theorem ce_inj (c : K.I) : Function.Injective (K.ce c) := by
  intro i j h
  rcases edgeOf_eq s h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact K.v_inj c h1
  · rw [← K.step] at h1 h2
    have e1 := K.v_inj c h1
    have e2 := K.v_inj c h2
    exfalso
    have h3 : ((2 : ℕ) : ZMod (K.ρ c)) = 0 := by
      rw [e1] at e2
      have : j + 2 = j + 0 := by rw [add_zero]; rw [← one_add_one_eq_two, ← add_assoc]; exact e2
      simpa using add_left_cancel this
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).mp h3)
    have := K.hρ c
    omega

theorem mem_ends {c : K.I} {i} {x : G} {a} (h : edgeOf s x a = K.ce c i) :
    (∃ k, K.v c k = x) ∧ ∃ k, K.v c k = x * lv s a := by
  rcases edgeOf_eq s h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨i, h1.symm⟩, ⟨i + 1, by rw [K.step, h2]⟩⟩
  · exact ⟨⟨i + 1, by rw [K.step, h1]⟩, ⟨i, h2.symm⟩⟩

theorem ce_ends (c : K.I) (i) : (∃ k, K.v c k = (K.ce c i).1) ∧
    ∃ k, K.v c k = tgt s (K.ce c i) := by
  rcases edgeOf_ends s (K.v c i) (K.l c i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨i, h1⟩, ⟨i + 1, by rw [K.step]; exact h2⟩⟩
  · exact ⟨⟨i + 1, by rw [K.step]; exact h2⟩, ⟨i, h1⟩⟩

/-- Number of edges of the cell `f` that occur in a list. -/
def cnt (f : K.I) (L : List (G × S)) : ℕ := Set.ncard {i | K.ce f i ∈ L}

theorem cnt_append (f : K.I) (L M) : K.cnt f (L ++ M) ≤ K.cnt f L + K.cnt f M := by
  unfold cnt
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_union_le _ _)
  intro i hi; simpa using hi

theorem cnt_le_length (f : K.I) (L) : K.cnt f L ≤ L.length := by
  classical
  unfold cnt
  rw [← Set.ncard_image_of_injective _ (K.ce_inj f)]
  refine le_trans (Set.ncard_le_ncard (t := (L.toFinset : Set (G × S))) ?_
    (Finset.finite_toSet _)) ?_
  · rintro _ ⟨i, hi, rfl⟩; simpa using hi
  · rw [Set.ncard_coe_finset]; exact List.toFinset_card_le L

theorem cnt_zero (f : K.I) (L) (h : ∀ k, K.ce f k ∉ L) : K.cnt f L = 0 := by
  unfold cnt
  rw [Set.ncard_eq_zero (Set.toFinite _)]
  ext i; simpa using h i

/-- Two distinct cells share few edges. -/
theorem cnt_inter {f g : K.I} (hfg : f ≠ g) (L) (hL : ∀ e ∈ L, ∃ k, K.ce g k = e) :
    24 * K.cnt f L ≤ 2 * K.ρ f + 24 := by
  classical
  by_cases hne : ∃ i, K.ce f i ∈ L
  swap
  · push Not at hne; rw [K.cnt_zero f L hne]; omega
  obtain ⟨i₀, h₀⟩ := hne
  obtain ⟨k₀, hk₀⟩ := hL _ h₀
  obtain ⟨⟨a₀, ha₀⟩, -⟩ := K.ce_common hk₀.symm
  have hr := K.hρ f
  set r : ℕ := (K.ρ f - 1) / 24 with hrdef
  have key : ∀ i, K.ce f i ∈ L → (i - i₀).valMinAbs ∈ Finset.Icc (-(r : ℤ)) r := by
    intro i hi
    obtain ⟨k, hk⟩ := hL _ hi
    obtain ⟨⟨a, ha⟩, -⟩ := K.ce_common hk.symm
    have h1 := K.piece f g hfg i₀ i a₀ a ha₀ ha
    rw [K.dist] at h1
    have : (i - i₀).valMinAbs.natAbs ≤ r := by omega
    rw [Finset.mem_Icc]; omega
  have hc : K.cnt f L ≤ (Finset.Icc (-(r : ℤ)) r).card := by
    unfold cnt
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun i ↦ (i - i₀).valMinAbs) (fun i hi ↦ ?_) ?_
      (Finset.finite_toSet _)
    · exact Finset.mem_coe.mpr (key i hi)
    · intro i _ j _ h
      exact sub_left_injective (ZMod.injective_valMinAbs h)
  rw [Int.card_Icc] at hc
  omega

/-- A geodesic contains at most half of a cell. -/
theorem cnt_geo (f : K.I) (x : G) (w) (hw : Geo s w) :
    2 * K.cnt f (edges s x w) ≤ K.ρ f := by
  by_cases hne : ∃ e ∈ edges s x w, ∃ k, K.ce f k = e
  swap
  · rw [K.cnt_zero f _ (fun k hk ↦ hne ⟨_, hk, k, rfl⟩)]; omega
  obtain ⟨u, a, t, rfl, ⟨k, hk⟩, ht⟩ := last_split s _ x w hne
  have hne' : ∃ e ∈ edges s x (u ++ [a]), ∃ k, K.ce f k = e :=
    ⟨edgeOf s (x * ev s u) a, by simp [edges_append], k, hk⟩
  obtain ⟨u', b, t', hub, ⟨k', hk'⟩, hu'⟩ := first_split s _ x _ hne'
  have hw' : Geo s (b :: t') := by
    have : u ++ a :: t = u' ++ ((b :: t') ++ t) := by
      rw [← List.append_assoc, ← hub]; simp
    rw [this] at hw; exact hw.right.left
  obtain ⟨-, i₂, h₂⟩ := K.mem_ends hk.symm
  obtain ⟨⟨i₁, h₁⟩, -⟩ := K.mem_ends hk'.symm
  have hend : x * ev s u * lv s a = x * ev s u' * ev s (b :: t') := by
    have := congrArg (ev s) hub
    simp only [ev_append, ev_cons, ev_nil, mul_one] at this
    rw [mul_assoc, this, ev_cons, mul_assoc]
  have hd : (b :: t').length ≤ K.ρ f / 2 := by
    rw [← hw'.len_eq, show ev s (b :: t') = (K.v f i₁)⁻¹ * K.v f i₂ by
      rw [h₁, h₂, hend]; group, K.dist]
    exact ZMod.natAbs_valMinAbs_le _
  have hsub : K.cnt f (edges s x (u ++ a :: t)) ≤
      K.cnt f (edges s (x * ev s u') (b :: t')) := by
    unfold cnt
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro i hi
    have hi' : K.ce f i ∈ edges s x (u ++ a :: t) := hi
    have e1 : u ++ a :: t = (u' ++ b :: t') ++ t := by rw [← hub]; simp
    rw [e1, edges_append, List.mem_append, edges_append, List.mem_append] at hi'
    rcases hi' with (h | h) | h
    · exact absurd ⟨i, rfl⟩ (hu' _ h)
    · exact h
    · refine absurd ⟨i, rfl⟩ (ht _ ?_)
      rw [← hub] at h; simpa [mul_assoc] using h
  have := K.cnt_le_length f (edges s (x * ev s u') (b :: t'))
  rw [edges_length] at this
  omega

/-- The word of `n` letters read from the vertex `i`. -/
def fw (c : K.I) (i : ZMod (K.ρ c)) : ℕ → List (S × Bool)
  | 0 => []
  | n + 1 => K.l c i :: fw c (i + 1) n

@[simp] theorem fw_length (c : K.I) (i n) : (K.fw c i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [fw, ih]

theorem fw_get (c : K.I) (i) (n k : ℕ) (hk : k < (K.fw c i n).length) :
    (K.fw c i n)[k] = K.l c (i + (k : ℕ)) := by
  induction n generalizing i k with
  | zero => simp at hk
  | succ n ih =>
    cases k with
    | zero => simp [fw]
    | succ k =>
      simp only [fw, List.getElem_cons_succ]
      rw [ih]; congr 1; push_cast; ring

theorem fw_ev (c : K.I) (i) (n : ℕ) : K.v c i * ev s (K.fw c i n) = K.v c (i + n) := by
  induction n generalizing i with
  | zero => simp [fw]
  | succ n ih =>
    rw [fw, ev_cons, ← mul_assoc, ← K.step, ih]; congr 1; push_cast; ring

theorem fw_edges (c : K.I) (i) (n : ℕ) : edges s (K.v c i) (K.fw c i n) =
    (List.range n).map fun k ↦ K.ce c (i + (k : ℕ)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [fw, edges_cons, ← K.step, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.cast_zero, add_zero]
    refine congrArg₂ _ rfl (List.map_congr_left fun k _ ↦ ?_)
    simp only [Function.comp, Nat.cast_succ]; congr 1; ring

theorem fw_nodup (c : K.I) (i) (n : ℕ) (hn : n ≤ K.ρ c) :
    (edges s (K.v c i) (K.fw c i n)).Nodup := by
  rw [fw_edges]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb h
  have h1 := add_left_cancel (K.ce_inj c h)
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [List.mem_range] at ha hb
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1

/-- A shortest arc between two vertices of a cell. -/
theorem arc (c : K.I) (i j) : ∃ w, K.v c i * ev s w = K.v c j ∧ 2 * w.length ≤ K.ρ c ∧
    (edges s (K.v c i) w).Nodup ∧ ∀ e ∈ edges s (K.v c i) w, ∃ k, K.ce c k = e := by
  have hle := ZMod.natAbs_valMinAbs_le (j - i)
  have hcoe := ZMod.coe_valMinAbs (j - i)
  set m := (j - i).valMinAbs
  rcases le_total 0 m with hm | hm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
    have hj : i + (n : ZMod (K.ρ c)) = j := by
      rw [hn] at hcoe; push_cast at hcoe; rw [hcoe]; ring
    refine ⟨K.fw c i n, by rw [fw_ev, hj], by rw [fw_length]; omega,
      K.fw_nodup c i n (by omega), ?_⟩
    rw [fw_edges]; intro e he
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
    exact ⟨_, rfl⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
    have hj : j + (n : ZMod (K.ρ c)) = i := by
      have : m = -(n : ℤ) := by omega
      rw [this] at hcoe; push_cast at hcoe
      rw [← neg_eq_iff_eq_neg.mpr hcoe.symm]; ring
    have hv := K.fw_ev c j n
    rw [hj] at hv
    have he := edges_invRev s (K.v c j) (K.fw c j n)
    rw [hv] at he
    refine ⟨FreeGroup.invRev (K.fw c j n), by rw [ev_invRev, ← hv]; group,
      by rw [FreeGroup.invRev_length, fw_length]; omega, ?_, ?_⟩
    · rw [he, List.nodup_reverse]; exact K.fw_nodup c j n (by omega)
    · rw [he, fw_edges]; intro e hm
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      exact ⟨_, rfl⟩

/-- The endpoints of a nonempty arc contained in another cell belong to that cell. -/
theorem ends_of_sub (b : K.I) (x : G) (w) (hne : w ≠ [])
    (h : ∀ e ∈ edges s x w, ∃ k, K.ce b k = e) :
    (∃ k, K.v b k = x) ∧ ∃ k, K.v b k = x * ev s w := by
  constructor
  · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨k, hk⟩ := h (edgeOf s x a) (by simp)
    exact (K.mem_ends hk.symm).1
  · obtain ⟨u, a, rfl⟩ : ∃ u a, w = u ++ [a] :=
      ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨k, hk⟩ := h (edgeOf s (x * ev s u) a) (by simp [edges_append])
    simpa [mul_assoc] using (K.mem_ends hk.symm).2

/-- Projection to a cell. -/
theorem lemB (c : K.I) : ∀ (n : ℕ) (γ β : List (S × Bool)) (x x' : G) (i j),
    γ.length + β.length ≤ n → Geo s γ → Geo s β →
    x * ev s γ = K.v c i → x' * ev s β = K.v c j →
    (∀ k, K.ce c k ∉ edges s x γ) → (∀ k, K.ce c k ∉ edges s x' β) →
    (x = x' ∨ ∃ b, b ≠ c ∧ (∃ k, K.v b k = x) ∧ (∃ k, K.v b k = x') ∧
      (∀ k, K.ce b k ∉ edges s x γ) ∧ (∀ k, K.ce b k ∉ edges s x' β)) →
    24 * len s ((K.v c i)⁻¹ * K.v c j) < K.ρ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ β x x' i j hn hγ hβ hx hx' hcγ hcβ hB
  obtain ⟨A, hA, hAl, hAn, hAe⟩ := K.arc c i j
  -- auxiliary return arc
  obtain ⟨σ, hσ, hσB⟩ : ∃ σ, x' * ev s σ = x ∧ (σ = [] ∨ ∃ b, b ≠ c ∧
      (∀ e ∈ edges s x' σ, ∃ k, K.ce b k = e) ∧ 2 * σ.length ≤ K.ρ b ∧
      (∀ k, K.ce b k ∉ edges s x γ) ∧ (∀ k, K.ce b k ∉ edges s x' β)) := by
    rcases hB with rfl | ⟨b, hbc, ⟨k, rfl⟩, ⟨k', rfl⟩, h1, h2⟩
    · exact ⟨[], by simp, .inl rfl⟩
    · obtain ⟨σ, h3, h4, -, h5⟩ := K.arc b k' k
      exact ⟨σ, h3, .inr ⟨b, hbc, h5, h4, h1, h2⟩⟩
  have hr := K.hρ c
  let W := γ ++ (A ++ (FreeGroup.invRev β ++ σ))
  have hWe : edges s x W = edges s x γ ++ (edges s (K.v c i) A ++
      ((edges s x' β).reverse ++ edges s x' σ)) := by
    simp only [W, edges_append, hx, hA]
    rw [← hx', edges_invRev]; simp
  have hW1 : ev s W = 1 := by
    have : x * ev s W = x := by
      simp only [W, ev_append, ev_invRev]
      calc x * (ev s γ * (ev s A * ((ev s β)⁻¹ * ev s σ)))
          = (x * ev s γ) * ev s A * (ev s β)⁻¹ * ev s σ := by group
        _ = x' * ev s σ := by rw [hx, hA, ← hx']; group
        _ = x := hσ
    simpa using this
  by_cases hfree : FreeGroup.mk W = 1
  · -- freely trivial loop
    by_cases hAnil : A = []
    · subst hAnil
      have : K.v c i = K.v c j := by simpa using hA
      rw [this, inv_mul_cancel]
      have : len s (1 : G) = 0 := Nat.le_zero.mp (by simpa using len_le s [])
      omega
    have hAσ : ∀ e ∈ edges s (K.v c i) A, e ∈ edges s x' σ := by
      intro e he
      by_contra hno
      have hz : net s e x W = 0 := by
        have := net_mk s e x (u := W) (w := []) (by rw [hfree]; rfl)
        simpa [net] using this
      obtain ⟨k, rfl⟩ := hAe e he
      have n1 := net_of_notMem s (hcγ k)
      have n2 : net s (K.ce c k) (K.v c j) (FreeGroup.invRev β) = 0 := by
        apply net_of_notMem
        rw [← hx', edges_invRev, List.mem_reverse]; exact hcβ k
      have n3 := net_of_notMem s hno
      have hback : K.v c j * ev s (FreeGroup.invRev β) = x' := by
        rw [ev_invRev, ← hx']; group
      simp only [W, net_append, hx, hA, hback, n1, n2, n3] at hz
      exact net_of_nodup s hAn he (by simpa using hz)
    rcases hσB with rfl | ⟨b, hbc, hσe, -⟩
    · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hAnil
      exact absurd (hAσ (edgeOf s (K.v c i) a) (by simp)) (by simp)
    · obtain ⟨⟨k, hk⟩, k', hk'⟩ := K.ends_of_sub b (K.v c i) A hAnil
        (fun e he ↦ hσe e (hAσ e he))
      rw [hA] at hk'
      exact K.piece c b hbc.symm i j k k' hk.symm hk'.symm
  · -- Greendlinger cell
    obtain ⟨f, hf⟩ := K.green x W hW1 hfree
    change 20 * K.ρ f ≤ 24 * K.cnt f (edges s x W) at hf
    rw [hWe] at hf
    have hrf := K.hρ f
    have c1 := K.cnt_append f (edges s x γ) (edges s (K.v c i) A ++
      ((edges s x' β).reverse ++ edges s x' σ))
    have c2 := K.cnt_append f (edges s (K.v c i) A)
      ((edges s x' β).reverse ++ edges s x' σ)
    have c3 := K.cnt_append f (edges s x' β).reverse (edges s x' σ)
    have c4 : K.cnt f (edges s x' β).reverse = K.cnt f (edges s x' β) := by simp [cnt]
    have lA := K.cnt_le_length f (edges s (K.v c i) A)
    have lσ := K.cnt_le_length f (edges s x' σ)
    rw [edges_length] at lA lσ
    by_cases hfc : f = c
    · subst hfc
      exfalso
      have z1 := K.cnt_zero f _ hcγ
      have z2 := K.cnt_zero f _ hcβ
      have z3 : 24 * K.cnt f (edges s x' σ) ≤ 2 * K.ρ f + 24 := by
        rcases hσB with rfl | ⟨b, hbc, hσe, -⟩
        · rw [List.length_nil] at lσ; omega
        · exact K.cnt_inter hbc.symm _ hσe
      omega
    have iA := K.cnt_inter hfc _ hAe
    by_cases hbad : ∃ k, K.ce f k ∈ edges s x γ
    swap
    · exfalso
      push Not at hbad
      have z1 := K.cnt_zero f _ hbad
      have g2 := K.cnt_geo f x' β hβ
      rcases hσB with rfl | ⟨b, hbc, hσe, hσl, h1, h2⟩
      · rw [List.length_nil] at lσ; omega
      · by_cases hfb : f = b
        · subst hfb; have z2 := K.cnt_zero f _ h2; omega
        · have := K.cnt_inter hfb _ hσe; omega
    by_cases hbad' : ∃ k, K.ce f k ∈ edges s x' β
    swap
    · exfalso
      push Not at hbad'
      have z1 := K.cnt_zero f _ hbad'
      have g2 := K.cnt_geo f x γ hγ
      rcases hσB with rfl | ⟨b, hbc, hσe, hσl, h1, h2⟩
      · rw [List.length_nil] at lσ; omega
      · by_cases hfb : f = b
        · subst hfb; have z2 := K.cnt_zero f _ h1; omega
        · have := K.cnt_inter hfb _ hσe; omega
    -- cut after the last edge in f
    obtain ⟨k₁, hk₁⟩ := hbad
    obtain ⟨k₂, hk₂⟩ := hbad'
    obtain ⟨u, a, t, rfl, ⟨m, hm⟩, ht⟩ :=
      last_split s (fun e ↦ ∃ k, K.ce f k = e) x γ ⟨_, hk₁, k₁, rfl⟩
    obtain ⟨u', a', t', rfl, ⟨m', hm'⟩, ht'⟩ :=
      last_split s (fun e ↦ ∃ k, K.ce f k = e) x' β ⟨_, hk₂, k₂, rfl⟩
    have e1 : edges s x (u ++ a :: t) = edges s x u ++ (edgeOf s (x * ev s u) a ::
        edges s (x * ev s u * lv s a) t) := by simp [edges_append]
    have e2 : edges s x' (u' ++ a' :: t') = edges s x' u' ++ (edgeOf s (x' * ev s u') a' ::
        edges s (x' * ev s u' * lv s a') t') := by simp [edges_append]
    have gt : Geo s t := by
      have : u ++ a :: t = (u ++ [a]) ++ t := by simp
      rw [this] at hγ; exact hγ.right
    have gt' : Geo s t' := by
      have : u' ++ a' :: t' = (u' ++ [a']) ++ t' := by simp
      rw [this] at hβ; exact hβ.right
    refine ih (t.length + t'.length) (by simp at hn; omega) t t'
      (x * ev s u * lv s a) (x' * ev s u' * lv s a') i j le_rfl gt gt'
      (by rw [← hx]; simp [mul_assoc]) (by rw [← hx']; simp [mul_assoc])
      (fun k hk ↦ hcγ k (by rw [e1]; simp [hk])) (fun k hk ↦ hcβ k (by rw [e2]; simp [hk]))
      (.inr ⟨f, hfc, (K.mem_ends hm.symm).2, (K.mem_ends hm'.symm).2,
        fun k hk ↦ ht _ hk ⟨k, rfl⟩, fun k hk ↦ ht' _ hk ⟨k, rfl⟩⟩)

/-- Entry point of a geodesic into a cell. -/
theorem entry (c : K.I) (i) (γ) (h : ev s γ = K.v c i) :
    ∃ u t, γ = u ++ t ∧ (∃ k, K.v c k = ev s u) ∧ ∀ k, K.ce c k ∉ edges s 1 u := by
  obtain ⟨u, t, h1, h2, h3⟩ := vertex_split s (fun g ↦ ∃ k, K.v c k = g) 1 γ
    ⟨i, by simpa using h.symm⟩
  exact ⟨u, t, h1, by simpa using h2, fun k hk ↦ h3 _ hk (K.ce_ends c k)⟩

end CellSystem
end CellGeometry

end LacunaryHyperbolic
