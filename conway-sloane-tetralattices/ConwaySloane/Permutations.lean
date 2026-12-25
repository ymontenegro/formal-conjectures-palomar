/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Sorted

/-!
# Permutations of the parameters

Each transposition, composed with suitable changes of sign, exchanges `L₊` and `L₋`. This is part
of Remark (ii) of Conway and Sloane.
-/

@[expose] public section

namespace ConwaySloane

open Equiv

/-- The signs that accompany the transposition `(i j)`. -/
def sgn (i j : Fin 4) : Fin 4 → ℤ :=
  if s(i, j) = s(0, 1) then ![1, 1, 1, -1]
  else if s(i, j) = s(0, 2) then ![1, -1, 1, 1]
  else if s(i, j) = s(0, 3) then ![1, 1, -1, 1]
  else ![1, -1, -1, -1]

/-- Signed transposition. -/
def P (i j : Fin 4) (v : Fin 4 → ℤ) : Fin 4 → ℤ := fun k => sgn i j k * v (swap i j k)

lemma sgn_mul_self (i j k : Fin 4) : sgn i j k * sgn i j k = 1 := by
  revert i j k; decide

lemma sgn_swap (i j k : Fin 4) (h : i ≠ j) : sgn i j k * sgn i j (swap i j k) = 1 := by
  revert i j k; decide

lemma P_P {i j : Fin 4} (h : i ≠ j) (v : Fin 4 → ℤ) : P i j (P i j v) = v := by
  ext k
  simp only [P, swap_apply_self, ← mul_assoc, sgn_swap i j k h, one_mul]

set_option maxHeartbeats 4000000 in
lemma Mem.P {s : ℤ} (hs : s = 1 ∨ s = -1) {i j : Fin 4} (hij : i ≠ j) {v : Fin 4 → ℤ}
    (h : Mem s v) : Mem (-s) (P i j v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : ∀ k, ConwaySloane.P i j v k = sgn i j k * v (swap i j k) := fun _ => rfl
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  clear e
  unfold Mem
  generalize ConwaySloane.P i j v = w at *
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp [sgn, swap_apply_def] at e0 e1 e2 e3
       rcases hs with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

lemma B_P (a : Fin 4 → ℝ) (i j : Fin 4) (v w : Fin 4 → ℤ) :
    B (a ∘ swap i j) (P i j v) (P i j w) = B a v w := by
  unfold B
  rw [← Equiv.sum_comp (swap i j) (fun k => a k * v k * w k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ((sgn i j k : ℤ) : ℝ) * (sgn i j k : ℤ) = 1 := by exact_mod_cast sgn_mul_self i j k
  simp only [P, Function.comp, Int.cast_mul]
  linear_combination (a (swap i j k) * v (swap i j k) * w (swap i j k)) * this

lemma P_bijOn {s : ℤ} (hs : s = 1 ∨ s = -1) {i j : Fin 4} (hij : i ≠ j) :
    Set.BijOn (P i j) {v | Mem s v} {v | Mem (-s) v} := by
  refine ⟨fun v hv => Mem.P hs hij hv, fun v _ w _ h => ?_, fun v hv => ⟨P i j v, ?_, P_P hij v⟩⟩
  · simpa [P_P hij] using congrArg (P i j) h
  · have hs' : -s = 1 ∨ -s = -1 := by omega
    simpa using Mem.P hs' hij hv

/-- Exchanging two parameters exchanges the two lattices. -/
theorem S_swap (a : Fin 4 → ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) {i j : Fin 4} (hij : i ≠ j) (t : ℝ) :
    S s a t = S (-s) (a ∘ swap i j) t :=
  S_eq_of_bijOn (P i j) (P_bijOn hs hij) (fun v w _ _ => B_P a i j v w) t

/-- The invariant separates `L₊` and `L₋`. -/
def Separa (a : Fin 4 → ℝ) : Prop := ∃ t, S 1 a t ≠ S (-1) a t

lemma separa_swap {a : Fin 4 → ℝ} {i j : Fin 4} (hij : i ≠ j) (h : Separa (a ∘ swap i j)) :
    Separa a := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun he => ht ?_⟩
  rw [S_swap a (Or.inl rfl) hij, S_swap a (Or.inr rfl) hij, neg_neg] at he
  exact he.symm

lemma separa_perm (σ : Perm (Fin 4)) : ∀ a : Fin 4 → ℝ, Separa (a ∘ σ) → Separa a := by
  induction σ using Perm.swap_induction_on with
  | one => intro a h; simpa using h
  | swap_mul σ i j hij ih =>
    intro a h
    exact separa_swap hij (ih (a ∘ swap i j) h)

/-- For four distinct positive parameters, in any order, the invariant separates. -/
theorem separa_of_injective {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hinj : Function.Injective a) :
    Separa a := by
  apply separa_perm (Tuple.sort a)
  have hm : StrictMono (a ∘ Tuple.sort a) :=
    (Tuple.monotone_sort a).strictMono_of_injective (hinj.comp (Tuple.sort a).injective)
  have l : ∀ i j, i < j → (a ∘ Tuple.sort a) i < (a ∘ Tuple.sort a) j := fun i j h => hm h
  exact ⟨_, (S_lt_of_sorted (a := a ∘ Tuple.sort a) (ha _) (l 0 1 (by decide)) (l 1 2 (by decide))
    (l 2 3 (by decide))).ne⟩

end ConwaySloane
