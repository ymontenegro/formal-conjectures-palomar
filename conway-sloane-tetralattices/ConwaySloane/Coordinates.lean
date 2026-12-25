/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Basic
public import Mathlib

/-!
# Integer coordinates

Since `T s * (T s)ᵀ = 12` for `s = ±1`, the lattice `T s ℤ⁴` is described by congruences. The map
`Ψ` changes the sign of the first coordinate divisible by `3`, as in Conway and Sloane.
-/

@[expose] public section

open Matrix

namespace ConwaySloane

/-- Congruences describing the lattice `T s ℤ⁴` for `s = ±1`. -/
def Mem (s : ℤ) (v : Fin 4 → ℤ) : Prop :=
  2 ∣ v 0 - v 1 ∧ 2 ∣ v 0 - v 2 ∧ 2 ∣ v 0 - v 3 ∧ 4 ∣ s * v 0 + v 1 + v 2 + v 3 ∧
    3 ∣ v 1 + v 2 + v 3 ∧ 3 ∣ v 0 + v 2 - v 3

/-- Weighted inner product `∑ aᵢ vᵢ wᵢ`. -/
def B (a : Fin 4 → ℝ) (v w : Fin 4 → ℤ) : ℝ := ∑ i, a i * v i * w i

lemma T_mulVec (s : ℤ) (x : Fin 4 → ℤ) :
    T s *ᵥ x = ![3 * s * x 0 + x 1 + x 2 + x 3, -x 0 + 3 * s * x 1 - x 2 + x 3,
      -x 0 + x 1 + 3 * s * x 2 - x 3, -x 0 - x 1 + x 2 + 3 * s * x 3] := by
  ext i
  fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma T_mul_transpose {s : ℤ} (hs : s = 1 ∨ s = -1) : T s * (T s)ᵀ = 12 := by
  rcases hs with rfl | rfl <;> decide

lemma transpose_mul_T {s : ℤ} (hs : s = 1 ∨ s = -1) : (T s)ᵀ * T s = 12 := by
  rcases hs with rfl | rfl <;> decide

lemma dvd12 {n : ℤ} (h4 : 4 ∣ n) (h3 : 3 ∣ n) : 12 ∣ n := by omega

/-- `Mem s` describes the lattice spanned by the columns of `T s`. -/
theorem mem_iff {s : ℤ} (hs : s = 1 ∨ s = -1) (v : Fin 4 → ℤ) :
    Mem s v ↔ ∃ x, T s *ᵥ x = v := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hs with rfl | rfl
    · obtain ⟨x, hx⟩ := dvd12 (n := 3 * v 0 - v 1 - v 2 - v 3) (by omega) (by omega)
      obtain ⟨y, hy⟩ := dvd12 (n := v 0 + 3 * v 1 + v 2 - v 3) (by omega) (by omega)
      obtain ⟨z, hz⟩ := dvd12 (n := v 0 - v 1 + 3 * v 2 + v 3) (by omega) (by omega)
      obtain ⟨w, hw⟩ := dvd12 (n := v 0 + v 1 - v 2 + 3 * v 3) (by omega) (by omega)
      clear h1 h2 h3 h4 h5 h6
      refine ⟨![x, y, z, w], ?_⟩
      rw [T_mulVec]
      ext i
      fin_cases i <;> simp <;> linarith
    · obtain ⟨x, hx⟩ := dvd12 (n := -3 * v 0 - v 1 - v 2 - v 3) (by omega) (by omega)
      obtain ⟨y, hy⟩ := dvd12 (n := v 0 - 3 * v 1 + v 2 - v 3) (by omega) (by omega)
      obtain ⟨z, hz⟩ := dvd12 (n := v 0 - v 1 - 3 * v 2 + v 3) (by omega) (by omega)
      obtain ⟨w, hw⟩ := dvd12 (n := v 0 + v 1 - v 2 - 3 * v 3) (by omega) (by omega)
      clear h1 h2 h3 h4 h5 h6
      refine ⟨![x, y, z, w], ?_⟩
      rw [T_mulVec]
      ext i
      fin_cases i <;> simp <;> linarith
  · rintro ⟨x, rfl⟩
    rw [T_mulVec]
    rcases hs with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

lemma T_injective {s : ℤ} (hs : s = 1 ∨ s = -1) : Function.Injective (T s).mulVec := by
  intro x y h
  have h' : (T s)ᵀ *ᵥ (T s *ᵥ x) = (T s)ᵀ *ᵥ (T s *ᵥ y) := congrArg _ h
  rw [mulVec_mulVec, mulVec_mulVec, transpose_mul_T hs] at h'
  ext i
  have := congrFun h' i
  simp only [show (12 : Matrix (Fin 4) (Fin 4) ℤ) = (12 : ℤ) • 1 from by decide, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul] at this
  omega

/-- Change of sign of the coordinate `i`. -/
def flip (i : Fin 4) (v : Fin 4 → ℤ) : Fin 4 → ℤ := fun j => if j = i then -v j else v j

/-- The first coordinate divisible by `3`. -/
def idx (v : Fin 4 → ℤ) : Fin 4 :=
  if 3 ∣ v 0 then 0 else if 3 ∣ v 1 then 1 else if 3 ∣ v 2 then 2 else 3

/-- The bijection of Conway and Sloane: change the sign of the first coordinate divisible by
`3`. -/
def Ψ (v : Fin 4 → ℤ) : Fin 4 → ℤ := flip (idx v) v

@[simp] lemma flip_flip (i : Fin 4) (v : Fin 4 → ℤ) : flip i (flip i v) = v := by
  ext j; by_cases h : j = i <;> simp [flip, h]

lemma flip_comm (i j : Fin 4) (v : Fin 4 → ℤ) : flip i (flip j v) = flip j (flip i v) := by
  ext k; simp only [flip]; split_ifs <;> rfl

lemma dvd_flip (i j : Fin 4) (v : Fin 4 → ℤ) : (3 ∣ flip i v j) ↔ 3 ∣ v j := by
  by_cases h : j = i <;> simp [flip, h]

@[simp] lemma idx_flip (i : Fin 4) (v : Fin 4 → ℤ) : idx (flip i v) = idx v := by
  simp only [idx, dvd_flip]

@[simp] lemma Ψ_Ψ (v : Fin 4 → ℤ) : Ψ (Ψ v) = v := by simp [Ψ]

lemma abs_Ψ (v : Fin 4 → ℤ) (i : Fin 4) : |Ψ v i| = |v i| := by
  by_cases h : i = idx v <;> simp [Ψ, flip, h]

/-- Every vector of the lattice has a coordinate divisible by `3`, and `idx` finds one. -/
lemma idx_dvd {s : ℤ} {v : Fin 4 → ℤ} (h : Mem s v) : 3 ∣ v (idx v) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := h
  have key : ¬ 3 ∣ v 0 → ¬ 3 ∣ v 1 → ¬ 3 ∣ v 2 → 3 ∣ v 3 := by
    intro a b c
    have h0 : v 0 % 3 = 1 ∨ v 0 % 3 = 2 := by omega
    have h2 : v 2 % 3 = 1 ∨ v 2 % 3 = 2 := by omega
    rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> omega
  unfold idx
  split_ifs with a b c
  exacts [a, b, c, key a b c]

set_option maxHeartbeats 2000000 in
lemma Mem.flip {s : ℤ} (hs : s = 1 ∨ s = -1) {v : Fin 4 → ℤ} (h : Mem s v) {i : Fin 4}
    (hi : 3 ∣ v i) : Mem (-s) (flip i v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : ∀ j, ConwaySloane.flip i v j = if j = i then -v j else v j := fun _ => rfl
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  clear e
  unfold Mem
  generalize ConwaySloane.flip i v = w at *
  rcases hs with rfl | rfl <;> fin_cases i <;> simp at hi e0 e1 e2 e3 <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma Mem.Ψ {s : ℤ} (hs : s = 1 ∨ s = -1) {v : Fin 4 → ℤ} (h : Mem s v) : Mem (-s) (Ψ v) :=
  h.flip hs (idx_dvd h)

lemma B_flip (a : Fin 4 → ℝ) (i : Fin 4) (v w : Fin 4 → ℤ) :
    B a (flip i v) (flip i w) = B a v w := by
  unfold B
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [flip, h]

lemma B_flip_left (a : Fin 4 → ℝ) (i : Fin 4) (v w : Fin 4 → ℤ) :
    B a (flip i v) w = B a v (flip i w) := by
  conv_rhs => rw [← B_flip a i, flip_flip]

lemma B_comm (a : Fin 4 → ℝ) (v w : Fin 4 → ℤ) : B a v w = B a w v := by
  unfold B; exact Finset.sum_congr rfl fun j _ => by ring

end ConwaySloane
