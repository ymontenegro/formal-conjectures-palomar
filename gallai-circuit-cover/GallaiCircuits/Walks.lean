/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Linarith

/-!
# Labelled walks

A walk is a list of steps of type `S`, each with a source `src` and a target `tgt`. The main lemma
extracts a simple closed walk of negative cost from any closed walk of negative cost.
-/

@[expose] public section

namespace Gallai

variable {S N : Type*} (src tgt : S → N)

/-- The list of steps leads from `x` to `y`. -/
def IsWalk : N → List S → N → Prop
  | x, [], y => x = y
  | x, s :: l, y => src s = x ∧ IsWalk (tgt s) l y

variable {src tgt}

theorem isWalk_append {a b : List S} {x z : N} :
    IsWalk src tgt x (a ++ b) z ↔ ∃ y, IsWalk src tgt x a y ∧ IsWalk src tgt y b z := by
  induction a generalizing x with
  | nil => simp [IsWalk]
  | cons s a ih => simp [IsWalk, ih, and_assoc]

/-- A list with a repeated source splits around a segment between two steps with that source. -/
theorem exists_split {l : List S} (h : ¬ (l.map src).Nodup) :
    ∃ a s b s' d, l = a ++ (s :: b ++ s' :: d) ∧ src s = src s' := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    by_cases ht : src t ∈ l.map src
    · obtain ⟨s', hs', he⟩ := List.mem_map.1 ht
      obtain ⟨b, d, rfl⟩ := List.append_of_mem hs'
      exact ⟨[], t, b, s', d, by simp, he.symm⟩
    · have : ¬ (l.map src).Nodup := fun h' => h (by
        rw [List.map_cons, List.nodup_cons]; exact ⟨ht, h'⟩)
      obtain ⟨a, s, b, s', d, rfl, he⟩ := ih this
      exact ⟨t :: a, s, b, s', d, by simp, he⟩

/-- Every closed walk of negative cost yields a simple one of negative cost using its steps. -/
theorem exists_simple_neg (c : S → ℤ) {x : N} {l : List S} (h : IsWalk src tgt x l x)
    (hc : (l.map c).sum < 0) :
    ∃ p m, IsWalk src tgt p m p ∧ (m.map src).Nodup ∧ (m.map c).sum < 0 ∧ ∀ s ∈ m, s ∈ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing x l with
  | _ n ih =>
    subst hn
    by_cases hd : (l.map src).Nodup
    · exact ⟨x, l, h, hd, hc, fun _ => id⟩
    obtain ⟨a, s, b, s', d, rfl, he⟩ := exists_split hd
    obtain ⟨y, ha, h'⟩ := isWalk_append.1 h
    obtain ⟨z, hb, hd'⟩ := isWalk_append.1 h'
    have hy : src s = y := hb.1
    have hz : src s' = z := hd'.1
    have hyz : y = z := by rw [← hy, ← hz, he]
    subst hyz
    by_cases hneg : ((s :: b).map c).sum < 0
    · obtain ⟨p, m, h1, h2, h3, h4⟩ := ih (s :: b).length (by simp; omega) hb hneg rfl
      exact ⟨p, m, h1, h2, h3, fun t ht => by
        have := h4 t ht
        simp only [List.mem_append]; tauto⟩
    · have hneg' : ((a ++ s' :: d).map c).sum < 0 := by
        simp only [List.map_append, List.sum_append] at hc hneg ⊢
        linarith
      obtain ⟨p, m, h1, h2, h3, h4⟩ := ih (a ++ s' :: d).length (by simp; omega)
        (isWalk_append.2 ⟨_, ha, hd'⟩) hneg' rfl
      exact ⟨p, m, h1, h2, h3, fun t ht => by
        have := h4 t ht
        simp only [List.mem_append] at this ⊢; tauto⟩

/-- Every nonempty closed walk yields a nonempty simple one using its steps. -/
theorem exists_simple {x : N} {l : List S} (h : IsWalk src tgt x l x) (hl : l ≠ []) :
    ∃ p m, IsWalk src tgt p m p ∧ (m.map src).Nodup ∧ m ≠ [] ∧ ∀ s ∈ m, s ∈ l := by
  obtain ⟨p, m, h1, h2, h3, h4⟩ := exists_simple_neg (fun _ => (-1 : ℤ)) h (by
    have := List.length_pos_iff.2 hl
    simp; omega)
  exact ⟨p, m, h1, h2, by rintro rfl; simp at h3, h4⟩

/-- The target of a step is the end of the walk or the source of a step of the walk. -/
theorem tgt_mem {x y : N} {l : List S} (h : IsWalk src tgt x l y) {s : S} (hs : s ∈ l) :
    tgt s = y ∨ tgt s ∈ l.map src := by
  induction l generalizing x with
  | nil => simp at hs
  | cons t l ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · cases l with
      | nil => exact Or.inl h.2
      | cons t' l => right; simp [h.2.1]
    · rcases ih h.2 hs with h | h
      · exact Or.inl h
      · right; simp only [List.map_cons, List.mem_cons]; exact Or.inr h

theorem start_mem {x : N} {l : List S} (h : IsWalk src tgt x l x) (hl : l ≠ []) :
    x ∈ l.map src := by
  cases l with
  | nil => exact absurd rfl hl
  | cons t l => simp [h.1]

theorem tgt_mem_closed {x : N} {l : List S} (h : IsWalk src tgt x l x) {s : S} (hs : s ∈ l) :
    tgt s ∈ l.map src := by
  rcases tgt_mem h hs with h' | h'
  · rw [h']; exact start_mem h (List.ne_nil_of_mem hs)
  · exact h'

end Gallai
