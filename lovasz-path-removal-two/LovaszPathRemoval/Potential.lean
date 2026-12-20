/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Initial
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

/-- The component reached from a vertex of the current remainder. -/
def piece (G : SimpleGraph V) (A : Set V) (x : V) : Set V :=
  {y | RIn G A x y}

variable {A B C D : Set V} {x y z : V}

theorem piece_sub (G : SimpleGraph V) (hx : x ∈ A) : piece G A x ⊆ A :=
  fun _ h => RIn.mem_of_mem h hx

theorem piece_eq (h : RIn G A x y) : piece G A x = piece G A y := by
  ext z
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

theorem keep_piece (hkeep : A \ piece G A x ⊆ B)
    (hy : y ∈ A \ piece G A x) : piece G A y ⊆ piece G B y := by
  intro z hz
  exact RIn.mono_of hz fun v hv =>
    hkeep ⟨hv.mem_of_mem hy.1, fun he => hy.2 (RIn.trans he hv.symm)⟩

variable [Fintype V]

/-- Sum the weights of vertices of S, with component sizes measured in A. -/
noncomputable def mass (G : SimpleGraph V) (A S : Set V) : ℕ := by
  classical
  exact ∑ v ∈ S.toFinset, 2 ^ (piece G A v).ncard

theorem mass_split (G : SimpleGraph V) (A : Set V) (h : C ⊆ B) :
    mass G A (B \ C) + mass G A C = mass G A B := by
  classical
  unfold mass
  rw [Set.toFinset_sdiff]
  exact Finset.sum_sdiff (Set.toFinset_subset_toFinset.mpr h)

theorem mass_extra (G : SimpleGraph V) (A : Set V) (hab : C ⊆ B)
    (hzb : z ∈ B) (hzc : z ∉ C) : mass G A C < mass G A B := by
  classical
  rw [← mass_split G A hab]
  apply Nat.lt_add_of_pos_left
  unfold mass
  apply Finset.sum_pos
  · exact fun _ _ => Nat.pow_pos (by decide)
  · refine ⟨z, ?_⟩
    simp [hzb, hzc]

theorem mass_mono (h : ∀ v ∈ C, piece G A v ⊆ piece G B v) :
    mass G A C ≤ mass G B C := by
  classical
  unfold mass
  exact Finset.sum_le_sum fun v hv => Nat.pow_le_pow_right (by decide)
    (Set.ncard_le_ncard (h v (Set.mem_toFinset.mp hv)))

theorem mass_piece (G : SimpleGraph V) (A : Set V) (x : V) :
    mass G A (piece G A x) = (piece G A x).ncard * 2 ^ (piece G A x).ncard := by
  classical
  let C := piece G A x
  calc
    _ = ∑ _v ∈ C.toFinset, 2 ^ C.ncard := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← piece_eq (show RIn G A x v from Set.mem_toFinset.mp hv)]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']

/-- If D gains a vertex, the weights of the old vertices of D at least double. -/
theorem mass_double (h : piece G A y ⊂ piece G B y) :
    mass G A (piece G A y) + mass G A (piece G A y) ≤ mass G B (piece G A y) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  have ha : RIn G A y v := Set.mem_toFinset.mp hv
  have hb : RIn G B y v := h.1 ha
  rw [← piece_eq ha, ← piece_eq hb, ← Nat.mul_two, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Set.ncard_lt_ncard h)

/-- Removing a smallest component and adding a vertex next to a different
component strictly increases the potential. Other components may merge. -/
theorem mass_detour (hx : x ∈ A) (hy : y ∈ A \ piece G A x)
    (hmin : (piece G A x).ncard ≤ (piece G A y).ncard)
    (hkeep : A \ piece G A x ⊆ B) (hz : z ∈ B) (hnew : z ∉ A) (hadj : G.Adj y z) :
    mass G A A < mass G B B := by
  let C := piece G A x
  let D := piece G A y
  let R := A \ C
  have hD : D ⊆ R := fun _ hu =>
    ⟨RIn.mem_of_mem hu hy.1, fun he => hy.2 (RIn.trans he (RIn.symm hu))⟩
  have hbig : D ⊂ piece G B y := by
    refine ⟨keep_piece hkeep hy, fun he => ?_⟩
    exact hnew (piece_sub G hy.1 (he (RIn.single (hkeep hy) hz hadj)))
  have h₁ : mass G A C ≤ mass G A D := by
    unfold C D
    rw [mass_piece, mass_piece]
    exact Nat.mul_le_mul hmin (Nat.pow_le_pow_right (by decide) hmin)
  have h₂ : mass G A D + mass G A D ≤ mass G B D := mass_double hbig
  have h₃ : mass G A (R \ D) ≤ mass G B (R \ D) :=
    mass_mono fun _ hu => keep_piece hkeep hu.1
  have h₄ : mass G B R < mass G B B := mass_extra _ _ hkeep hz (fun h => hnew h.1)
  have h₅ : mass G A R + mass G A C = mass G A A := mass_split G A (piece_sub G hx)
  have h₆ := mass_split G A hD
  have h₇ := mass_split G B hD
  omega

end LovaszPathRemoval
