/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Cuts
public import Mathlib.Tactic.Ring

/-! # Parameters for the two cores and the requests inside the second core -/

@[expose] public section

namespace LovaszPathRemoval.Edge

def width (k : ℕ) := 36 * k ^ 2

def threshold (k : ℕ) := 6 * (width k) ^ 2 + k + 2

theorem threshold_eq (k : ℕ) : threshold k = 7776 * k ^ 4 + k + 2 := by
  unfold threshold width
  ring

variable {k m q r : ℕ}

theorem square_le (hk : 0 < k) : k ≤ k ^ 2 := by
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ hk

theorem requests (hm : m < k) (hr : r ≤ m ^ 2 + k * m + m + 2) :
    r ≤ 2 * k ^ 2 := by
  have h1 := Nat.mul_le_mul_left m (show m + 1 ≤ k from hm)
  have h2 := Nat.mul_le_mul_left k (show m + 1 ≤ k from hm)
  rw [Nat.mul_add, Nat.mul_one, mul_comm m k] at h1
  rw [Nat.mul_add, Nat.mul_one] at h2
  simp only [pow_two] at hr ⊢
  omega

theorem room_link (hm : m < k) (hr : r ≤ m ^ 2 + k * m + m + 2)
    (hq : width k ≤ q) : 18 * r ≤ q := by
  have h := requests hm hr
  unfold width at hq
  omega

theorem room_core (hk : 0 < k) :
    0 < width k ∧ 6 * (2 * k) ^ 2 + 2 ≤ threshold k := by
  have h1 := square_le hk
  have h2 : 2 * k ≤ width k := by unfold width; omega
  have h3 := Nat.pow_le_pow_left h2 2
  unfold threshold
  omega

theorem room_side (hm : m < k) :
    6 * (width k) ^ 2 + m + 2 ≤ threshold k := by unfold threshold; omega

/-- The forbidden set on the inside includes the boundary, at most m first
contacts and at most two extremal vertices for each of k times m paths. -/
theorem room_contact (hm : m < k) (hq : width k ≤ q) :
    2 * q ^ 2 + m + 2 * (k * m) + 2 < 4 * q ^ 2 ∧
    2 * q ^ 2 + 2 * m + 2 * (k * m) + 4 < 6 * q ^ 2 + k + 2 ∧
    m + 2 ≤ 2 * k := by
  have hk : 0 < k := by omega
  have h1 := square_le hk
  have h2 : k * m ≤ k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left k hm.le
  unfold width at hq
  have h3 := square_le (k := q) (by omega)
  omega

end LovaszPathRemoval.Edge
