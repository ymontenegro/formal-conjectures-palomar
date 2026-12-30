/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

noncomputable section
namespace LacunaryHyperbolic

namespace Hyperbolicity
variable {X : Type*} [MetricSpace X]

def Between (x y p : X) : Prop := dist x p + dist p y = dist x y
def gp (o x y : X) : ℝ := (dist o x + dist o y - dist x y) / 2

lemma gp_nonneg (o x y : X) : 0 ≤ gp o x y := by
  have := dist_triangle x o y
  rw [dist_comm x o] at this
  unfold gp; linarith
lemma gp_le_right (o x y : X) : gp o x y ≤ dist o y := by
  have := dist_triangle o y x
  rw [dist_comm y x] at this
  unfold gp; linarith
lemma gp_le_dist_of_between (o x y q : X) (h : Between x y q) : gp o x y ≤ dist o q := by
  have hx := dist_triangle o q x
  have hy := dist_triangle o q y
  rw [dist_comm q x] at hx
  unfold gp Between at *; linarith

/-- Points before the Gromov product are not close to the opposite side. -/
lemma thin_near_initial_side (o x y p : X) (r : ℝ)
    (hbefore : dist o p + r < gp o x y)
    (hthin : ∃ q, (Between o x q ∨ Between x y q) ∧ dist p q ≤ r) :
    ∃ q, Between o x q ∧ dist p q ≤ r := by
  obtain ⟨q, hq, hd⟩ := hthin
  rcases hq with hq | hq
  · exact ⟨q,hq,hd⟩
  · have hg := gp_le_dist_of_between o x y q hq
    have ht := dist_triangle o p q
    linarith

/-- Discrete geodesics and thin triangles in a set of vertices give a four-point inequality.
The interior points may lie outside the set. -/
theorem four_point_of_local_thin (S : Set X) (r : ℝ) (hr : 1 ≤ r)
    (hpoint : ∀ o ∈ S, ∀ y ∈ S, ∀ k : ℕ, (k : ℝ) ≤ dist o y →
      ∃ p, Between o y p ∧ dist o p = k)
    (hthin : ∀ o ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ p, Between o y p →
      ∃ q, (Between o x q ∨ Between x y q) ∧ dist p q ≤ r) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 10 * r := by
  have prod : ∀ o ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      min (gp o x y) (gp o z y) ≤ gp o x z + 5 * r := by
    intro o ho x hx y hy z hz
    let m := min (gp o x y) (gp o z y)
    by_cases hm : m ≤ 2 * r
    · have hn := gp_nonneg o x z
      change m ≤ _
      linarith
    have hm0 : 0 ≤ m - 2*r := by linarith
    let k := ⌊m - 2*r⌋₊
    have hk : (k : ℝ) ≤ m - 2*r := Nat.floor_le hm0
    have hkl : m - 2*r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmy : m ≤ dist o y := (min_le_left _ _).trans (gp_le_right o x y)
    obtain ⟨p, hp, hpk⟩ := hpoint o ho y hy k (by linarith)
    have hmx : m ≤ gp o x y := min_le_left _ _
    have hmz : m ≤ gp o z y := min_le_right _ _
    obtain ⟨qx, hqx, hpx⟩ := thin_near_initial_side o x y p r
      (by rw [hpk]; linarith) (hthin o ho x hx y hy p hp)
    obtain ⟨qz, hqz, hpz⟩ := thin_near_initial_side o z y p r
      (by rw [hpk]; linarith) (hthin o ho z hz y hy p hp)
    have tx := dist_triangle o qx p
    have tz := dist_triangle o qz p
    rw [dist_comm qx p, hpk] at tx
    rw [dist_comm qz p, hpk] at tz
    have tq := dist_triangle qx p qz
    rw [dist_comm qx p] at tq
    have tf := dist_triangle x qx z
    have tf' := dist_triangle qx qz z
    rw [dist_comm x qx] at tf
    unfold Between at hqx hqz
    change m ≤ _
    unfold gp
    linarith
  intro x hx y hy z hz w hw
  have hp := prod w hw x hx z hz y hy
  by_cases h : gp w x z ≤ gp w y z
  · rw [min_eq_left h] at hp
    have hm := le_max_left (dist x z + dist y w) (dist x w + dist y z)
    unfold gp at hp
    rw [dist_comm w y, dist_comm w z] at hp
    linarith
  · rw [min_eq_right (le_of_not_ge h)] at hp
    have hm := le_max_right (dist x z + dist y w) (dist x w + dist y z)
    unfold gp at hp
    rw [dist_comm w x, dist_comm w z] at hp
    linarith

end Hyperbolicity

end LacunaryHyperbolic
