/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Edges that are not bridges

In a long-range percolation on `Γ` with a small kernel, the open edges that lie on a closed path of
open edges have finite total measure. The edge `(j, u)` joins `u` to `γ j * u`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GaboriauLyons

section Words
variable {J Γ : Type*} [Group Γ] (γ : J → Γ)

/-- The step `(j, true)` goes from `u` to `γ j * u`, and `(j, false)` from `u` to `(γ j)⁻¹ * u`. -/
def step (u : Γ) (a : J × Bool) : Γ := if a.2 then γ a.1 * u else (γ a.1)⁻¹ * u

/-- The edge crossed by a step, given by its index and its origin. -/
def edge (u : Γ) (a : J × Bool) : J × Γ := (a.1, if a.2 then u else (γ a.1)⁻¹ * u)

def last (u : Γ) : List (J × Bool) → Γ
  | [] => u
  | a :: s => last (step γ u a) s

def edges (u : Γ) : List (J × Bool) → List (J × Γ)
  | [] => []
  | a :: s => edge γ u a :: edges (step γ u a) s

def verts (u : Γ) : List (J × Bool) → List Γ
  | [] => [u]
  | a :: s => u :: verts (step γ u a) s

theorem mem_verts_self (u : Γ) (s : List (J × Bool)) : u ∈ verts γ u s := by
  cases s <;> simp [verts]

theorem edge_ends (u : Γ) (a : J × Bool) :
    u = (edge γ u a).2 ∨ u = γ (edge γ u a).1 * (edge γ u a).2 := by
  rcases a with ⟨j, _ | _⟩ <;> simp [edge]

theorem ends_mem (u : Γ) (s : List (J × Bool)) (e : J × Γ) (he : e ∈ edges γ u s) :
    e.2 ∈ verts γ u s ∧ γ e.1 * e.2 ∈ verts γ u s := by
  induction s generalizing u with
  | nil => simp [edges] at he
  | cons a s ih =>
    rcases List.mem_cons.1 he with rfl | he
    · have h := mem_verts_self γ (step γ u a) s
      rcases a with ⟨j, _ | _⟩ <;> simp_all [edge, step, verts]
    · exact ⟨List.mem_cons_of_mem _ (ih _ he).1, List.mem_cons_of_mem _ (ih _ he).2⟩

theorem edges_nodup (u : Γ) (s : List (J × Bool)) (h : (verts γ u s).Nodup) :
    (edges γ u s).Nodup := by
  induction s generalizing u with
  | nil => simp [edges]
  | cons a s ih =>
    rw [verts, List.nodup_cons] at h
    rw [edges, List.nodup_cons]
    refine ⟨fun he => h.1 ?_, ih _ h.2⟩
    have := ends_mem γ _ _ _ he
    rcases edge_ends γ u a with h' | h'
    · have h := this.1
      rwa [← h'] at h
    · have h := this.2
      rwa [← h'] at h

theorem suffix_at (u v : Γ) (t : List (J × Bool)) (h : u ∈ verts γ v t) :
    ∃ t', last γ u t' = last γ v t ∧ edges γ u t' ⊆ edges γ v t ∧
      (verts γ u t').Sublist (verts γ v t) := by
  induction t generalizing v with
  | nil =>
    obtain rfl : u = v := by simpa [verts] using h
    exact ⟨[], rfl, by simp, List.Sublist.refl _⟩
  | cons a t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a :: t, rfl, by simp, List.Sublist.refl _⟩
    · obtain ⟨t', h1, h2, h3⟩ := ih _ h
      exact ⟨t', h1, h2.trans (List.subset_cons_self _ _), h3.trans (List.sublist_cons_self _ _)⟩

/-- A walk along edges of `G` can be shortened to one without repeated vertices. -/
theorem exists_path (G : Set (J × Γ)) {u v : Γ}
    (h : Relation.ReflTransGen (fun u v => ∃ a, step γ u a = v ∧ edge γ u a ∈ G) u v) :
    ∃ s, last γ u s = v ∧ (∀ e ∈ edges γ u s, e ∈ G) ∧ (verts γ u s).Nodup := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl, by simp [edges], by simp [verts]⟩
  | head h _ ih =>
    obtain ⟨a, rfl, ha⟩ := h
    obtain ⟨t, h1, h2, h3⟩ := ih
    rename_i u _
    by_cases hu : u ∈ verts γ (step γ u a) t
    · obtain ⟨t', k1, k2, k3⟩ := suffix_at γ _ _ _ hu
      exact ⟨t', k1.trans h1, fun e he => h2 e (k2 he), k3.nodup h3⟩
    · refine ⟨a :: t, h1, fun e he => ?_, List.nodup_cons.2 ⟨hu, h3⟩⟩
      rcases List.mem_cons.1 he with rfl | he
      exacts [ha, h2 e he]

/-- The weight of a word. -/
noncomputable def wt (p : J → ℝ≥0∞) (s : List (J × Bool)) : ℝ≥0∞ := (s.map fun a => p a.1).prod

theorem wt_edges (p : J → ℝ≥0∞) (u : Γ) (s : List (J × Bool)) :
    ((edges γ u s).map fun e => p e.1).prod = wt p s := by
  induction s generalizing u with
  | nil => rfl
  | cons a s ih => simp only [edges, wt, List.map_cons, List.prod_cons] at ih ⊢; rw [ih]; rfl

/-- Words of length `k`. -/
abbrev Wd (J : Type*) (k : ℕ) := {s : List (J × Bool) // s.length = k}

def wdSucc (J : Type*) (k : ℕ) : (J × Bool) × Wd J k ≃ Wd J (k + 1) where
  toFun q := ⟨q.1 :: q.2.1, by simp [q.2.2]⟩
  invFun s := (s.1.head (by rintro h; simpa [h] using s.2), ⟨s.1.tail, by simp [s.2]⟩)
  left_inv q := by simp
  right_inv s := by simp

theorem sum_wt_le {p : J → ℝ≥0∞} {w : Γ → ℝ≥0∞} {κ : ℝ≥0∞}
    (hw : ∀ u, ∑' j, p j * (w (γ j * u) + w ((γ j)⁻¹ * u)) ≤ κ * w u) (k : ℕ) (u : Γ) :
    ∑' s : Wd J k, wt p s.1 * w (last γ u s.1) ≤ κ ^ k * w u := by
  induction k generalizing u with
  | zero =>
    rw [tsum_eq_single (⟨[], rfl⟩ : Wd J 0) fun b hb =>
      (hb (Subtype.ext (List.length_eq_zero_iff.1 b.2))).elim]
    simp [wt, last]
  | succ k ih =>
    rw [← (wdSucc J k).tsum_eq, tsum_prod']
    calc _ = ∑' a : J × Bool, p a.1 * ∑' s : Wd J k, wt p s.1 * w (last γ (step γ u a) s.1) := by
          refine tsum_congr fun a => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun s => ?_
          simp [wdSucc, wt, last, mul_assoc]
      _ ≤ ∑' a : J × Bool, p a.1 * (κ ^ k * w (step γ u a)) := by gcongr with a; exact ih _
      _ = κ ^ k * ∑' j, p j * (w (γ j * u) + w ((γ j)⁻¹ * u)) := by
          rw [tsum_prod', ← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [tsum_bool]
          simp only [step, ite_true, Bool.false_eq_true, ite_false]
          ring
      _ ≤ κ ^ k * (κ * w u) := by gcongr; exact hw u
      _ = κ ^ (k + 1) * w u := by ring

end Words

variable {J Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

/-- In the graph that is open at `x`, the ends of the edge `(j, 1)` are joined without using it. -/
def NonBridge (γ : J → Γ) (O : J → Set X) (j : J) (x : X) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ a, step γ u a = v ∧
    edge γ u a ∈ {e : J × Γ | e.2 • x ∈ O e.1 ∧ e ≠ (j, 1)}) (γ j) 1

theorem tsum_measure_nonBridge_le [Countable J] {μ : Measure X} (γ : J → Γ) (hγ : ∀ j, γ j ≠ 1)
    (O : J → Set X) (p : J → ℝ≥0∞)
    (hind : ∀ F : Finset (J × Γ), μ (⋂ e ∈ F, {x | e.2 • x ∈ O e.1}) ≤ ∏ e ∈ F, p e.1)
    (w : Γ → ℝ≥0∞) (hw0 : w 1 ≠ 0) (hwt : w 1 ≠ ∞) {κ : ℝ≥0∞}
    (hw : ∀ u, ∑' j, p j * (w (γ j * u) + w ((γ j)⁻¹ * u)) ≤ κ * w u) :
    ∑' j, μ {x | x ∈ O j ∧ NonBridge γ O j x} ≤ ∑' k, κ ^ (k + 2) := by
  classical
  -- the event of a closed word
  let Ev : List (J × Bool) → Set X := fun s =>
    {x | last γ 1 s = 1 ∧ (edges γ 1 s).Nodup ∧ ∀ e ∈ edges γ 1 s, e.2 • x ∈ O e.1}
  have hEv : ∀ s, μ (Ev s) * w 1 ≤ wt p s * w (last γ 1 s) := by
    intro s
    by_cases h : last γ 1 s = 1 ∧ (edges γ 1 s).Nodup
    · rw [h.1]
      gcongr
      calc μ (Ev s) ≤ μ (⋂ e ∈ (edges γ 1 s).toFinset, {x | e.2 • x ∈ O e.1}) :=
            measure_mono fun x hx => by simpa using fun a b hab => hx.2.2 (a, b) hab
        _ ≤ _ := hind _
        _ = wt p s := by rw [List.prod_toFinset _ h.2, wt_edges]
    · have : Ev s = ∅ := eq_empty_of_forall_notMem fun x hx => h ⟨hx.1, hx.2.1⟩
      simp [this]
  have hcover : ∀ j, {x | x ∈ O j ∧ NonBridge γ O j x} ⊆
      ⋃ k, ⋃ s : Wd J (k + 1), Ev ((j, true) :: s.1) := by
    rintro j x ⟨hx, hn⟩
    obtain ⟨s, h1, h2, h3⟩ := exists_path γ _ hn
    have hs : s ≠ [] := by rintro rfl; exact hγ j h1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hs)
    have hst : step γ 1 (j, true) = γ j := by simp [step]
    have hed : edge γ 1 (j, true) = (j, 1) := by simp [edge]
    refine mem_iUnion₂.2 ⟨k, ⟨s, hk⟩, ?_, ?_, ?_⟩
    · simpa only [last, hst] using h1
    · simp only [edges, hst, hed]
      exact List.nodup_cons.2 ⟨fun h => (h2 _ h).2 rfl, edges_nodup γ _ _ h3⟩
    · simp only [edges, hst, hed, List.mem_cons]
      rintro e (rfl | he)
      · simpa using hx
      · exact (h2 e he).1
  have hk : ∀ k, ∑' s : Wd J k, μ (Ev s.1) ≤ κ ^ k := by
    intro k
    have h1 : ∑' s : Wd J k, μ (Ev s.1) * w 1 ≤ ∑' s : Wd J k, wt p s.1 * w (last γ 1 s.1) :=
      tsum_le_tsum fun s => hEv s.1
    have h2 : (∑' s : Wd J k, μ (Ev s.1)) * w 1 ≤ κ ^ k * w 1 := by
      rw [← ENNReal.tsum_mul_right]
      exact h1.trans (sum_wt_le γ hw k 1)
    calc _ = (∑' s : Wd J k, μ (Ev s.1)) * w 1 / w 1 := (ENNReal.mul_div_cancel_right hw0 hwt).symm
      _ ≤ κ ^ k * w 1 / w 1 := ENNReal.div_le_div_right h2 _
      _ = κ ^ k := ENNReal.mul_div_cancel_right hw0 hwt
  have hk' : ∀ k, ∑' j, ∑' s : Wd J (k + 1), μ (Ev ((j, true) :: s.1)) ≤
      ∑' s : Wd J (k + 1 + 1), μ (Ev s.1) := by
    intro k
    have e : ∑' s : Wd J (k + 1 + 1), μ (Ev s.1) =
        ∑' j, ∑' b, ∑' s : Wd J (k + 1), μ (Ev ((j, b) :: s.1)) := by
      rw [← (wdSucc J (k + 1)).tsum_eq, tsum_prod', tsum_prod']
      rfl
    rw [e]
    refine tsum_le_tsum fun j => ?_
    exact le_tsum (f := fun b => ∑' s : Wd J (k + 1), μ (Ev ((j, b) :: s.1))) true
  calc _ ≤ ∑' j, ∑' k, ∑' s : Wd J (k + 1), μ (Ev ((j, true) :: s.1)) := by
        refine tsum_le_tsum fun j => (measure_mono (hcover j)).trans ?_
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
        have : Countable (Wd J (k + 1)) := Subtype.countable
        exact measure_iUnion_le _
    _ = ∑' k, ∑' j, ∑' s : Wd J (k + 1), μ (Ev ((j, true) :: s.1)) := tsum_comm
    _ ≤ ∑' k, κ ^ (k + 2) := by
        exact tsum_le_tsum fun k => (hk' k).trans (hk (k + 2))

end GaboriauLyons
