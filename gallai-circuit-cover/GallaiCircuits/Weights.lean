/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GallaiCircuits.Walks
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Ring

/-!
# Circuits of a digraph and coherent weights

`exists_coherent` plays the part of Lemma 1 of Bessy and Thomassé, the existence of a coherent
cyclic order. The total weight of a circuit replaces its index.
-/

@[expose] public section

namespace Gallai

variable {V : Type*}

/-- A walk in `V` whose steps are ordered pairs. -/
abbrev Walk (x : V) (l : List (V × V)) (y : V) : Prop := IsWalk Prod.fst Prod.snd x l y

/-- A simple directed circuit, given by its list of arcs. -/
structure IsCirc (Adj : V → V → Prop) (l : List (V × V)) : Prop where
  closed : ∃ x, Walk x l x
  ne : l ≠ []
  nodup : (l.map Prod.fst).Nodup
  adj : ∀ s ∈ l, Adj s.1 s.2

/-- The weight of a list of arcs. For a circuit it plays the part of the index. -/
def wt (w : V → V → ℤ) (l : List (V × V)) : ℤ := (l.map fun s => w s.1 s.2).sum

theorem exists_walk {Adj : V → V → Prop} {u v : V} (h : Relation.ReflTransGen Adj u v) :
    ∃ l, Walk u l v ∧ ∀ s ∈ l, Adj s.1 s.2 := by
  induction h with
  | refl => exact ⟨[], rfl, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨l ++ [(b, c)], isWalk_append.2 ⟨b, h1, rfl, rfl⟩, ?_⟩
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact h2 s hs
    · rw [List.mem_singleton.1 hs]; exact hbc

/-- In a strong digraph every arc lies in a circuit. -/
theorem exists_circ_of_adj [DecidableEq V] {Adj : V → V → Prop}
    (hD : ∀ u v, Relation.ReflTransGen Adj u v) {u v : V} (huv : Adj u v) :
    ∃ l, IsCirc Adj l ∧ (u, v) ∈ l := by
  obtain ⟨l, h1, h2⟩ := exists_walk (hD v u)
  have hz : ∀ m : List (V × V), (m.map fun s => if s = (u, v) then (-1 : ℤ) else 0).sum ≤ 0 := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> linarith
  obtain ⟨p, m, h3, h4, h5, h6⟩ := exists_simple_neg (src := Prod.fst) (tgt := Prod.snd)
    (fun s : V × V => if s = (u, v) then (-1 : ℤ) else 0) (x := u) (l := (u, v) :: l)
    ⟨rfl, h1⟩ (by
      have := hz l
      simp only [List.map_cons, List.sum_cons, ite_true]; linarith)
  have hm : (u, v) ∈ m := by
    by_contra hm
    have : (m.map fun s => if s = (u, v) then (-1 : ℤ) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      rw [ite_eq_right]; rintro rfl; exact hm hs
    omega
  refine ⟨m, ⟨⟨p, h3⟩, List.ne_nil_of_mem hm, h4, fun s hs => ?_⟩, hm⟩
  rcases List.mem_cons.1 (h6 s hs) with rfl | h
  · exact huv
  · exact h2 s h

theorem wt_sub_ite [DecidableEq V] (w : V → V → ℤ) (u v : V) (l : List (V × V)) :
    wt (fun a b => w a b - if (a, b) = (u, v) then 1 else 0) l = wt w l - l.count (u, v) := by
  induction l with
  | nil => simp [wt]
  | cons s l ih =>
    simp only [wt, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- Coherent weights: every circuit has weight at least `1`, and every arc lies in a circuit of
weight exactly `1`. -/
theorem exists_coherent [Fintype V] {Adj : V → V → Prop}
    (hD : ∀ u v, Relation.ReflTransGen Adj u v) :
    ∃ w : V → V → ℤ, (∀ l, IsCirc Adj l → 1 ≤ wt w l) ∧
      ∀ u v, Adj u v → ∃ l, IsCirc Adj l ∧ (u, v) ∈ l ∧ wt w l = 1 := by
  classical
  have hex : ∀ p : V × V, ∃ l, Adj p.1 p.2 → IsCirc Adj l ∧ p ∈ l := fun p => by
    by_cases h : Adj p.1 p.2
    · obtain ⟨l, hl⟩ := exists_circ_of_adj hD h
      exact ⟨l, fun _ => hl⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose C hC using hex
  let Φ : (V → V → ℤ) → ℤ := fun w => ∑ p : V × V, if Adj p.1 p.2 then wt w (C p) else 0
  let G : Set (V → V → ℤ) := {w | ∀ l, IsCirc Adj l → 1 ≤ wt w l}
  have hG : ∀ w ∈ G, 0 ≤ Φ w := fun w hw => Finset.sum_nonneg fun p _ => by
    split_ifs with h
    · linarith [hw _ (hC p h).1]
    · exact le_rfl
  have hne : G.Nonempty := ⟨fun _ _ => 1, fun l hl => by
    have := List.length_pos_iff.2 hl.ne
    simp [wt]; omega⟩
  obtain ⟨w, hw, hmin⟩ := WellFounded.has_min (measure fun w => (Φ w).toNat).wf G hne
  refine ⟨w, hw, fun u v huv => ?_⟩
  by_contra hno
  push Not at hno
  let w' : V → V → ℤ := fun a b => w a b - if (a, b) = (u, v) then 1 else 0
  have hwt : ∀ l, wt w' l = wt w l - l.count (u, v) := wt_sub_ite w u v
  have hw' : w' ∈ G := fun l hl => by
    have h1 := hw l hl
    rw [hwt]
    by_cases hm : (u, v) ∈ l
    · have h2 := hno l hl hm
      have h3 : l.count (u, v) ≤ 1 := List.nodup_iff_count_le_one.1 (List.Nodup.of_map _ hl.nodup) _
      omega
    · rw [List.count_eq_zero_of_not_mem hm]; simpa using h1
  have hlt : Φ w' < Φ w := by
    apply Finset.sum_lt_sum
    · intro p _
      split_ifs
      · rw [hwt]; omega
      · exact le_rfl
    · refine ⟨(u, v), Finset.mem_univ _, ?_⟩
      have h1 := List.count_pos_iff.2 (hC (u, v) huv).2
      rw [ite_eq_left huv, ite_eq_left huv, hwt]; omega
  have h1 := hG _ hw'
  exact hmin w' hw' (show (Φ w').toNat < (Φ w).toNat by omega)

end Gallai
