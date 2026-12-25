/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.Set.Finite.Lattice

/-!
# One half of a theorem of Kuratowski

A product of sets of cardinals `ℵ_0, …, ℵ_(N-1)` is not covered by `N` sets of which the `i`-th has
finite fibers in direction `i`. The points of the product are functions `ℕ → T`, and the
coordinates from `N` on play no role.
-/

@[expose] public section

open Cardinal Set Function

universe u

namespace Clouds.Proofs

variable {T : Type u}

lemma mk_box_lt (A : ℕ → Set T) (m : ℕ) (hA : ∀ i < m, #(A i) ≤ ℵ_ i) (q : ℕ → T) :
    #{p : ℕ → T | (∀ i < m, p i ∈ A i) ∧ ∀ i, m ≤ i → p i = q i} < ℵ_ m := by
  rcases m with _ | m
  · refine lt_of_le_of_lt (mk_le_mk_of_subset (t := {q}) ?_) (by simp)
    intro p hp
    exact funext fun i => hp.2 i (Nat.zero_le i)
  · have hc : ℵ₀ ≤ ℵ_ (m : Ordinal.{u}) := aleph0_le_aleph _
    let B : Set T := ⋃ i : ULift.{u} (Fin (m + 1)), A i.down
    have hB : #B ≤ ℵ_ (m : Ordinal.{u}) := by
      refine (mk_iUnion_le_sum_mk).trans
        ((sum_le_sum _ (fun _ => ℵ_ (m : Ordinal.{u})) fun i => ?_).trans ?_)
      · refine (hA _ i.down.2).trans (aleph_le_aleph.2 ?_)
        exact_mod_cast Nat.lt_succ_iff.1 i.down.2
      · rw [sum_const', ← mul_eq_self hc]
        exact mul_le_mul' ((mk_lt_aleph0 (α := ULift.{u} (Fin (m + 1)))).le.trans hc) (mul_eq_self hc).le
    have hle : #{p : ℕ → T | (∀ i < m + 1, p i ∈ A i) ∧ ∀ i, m + 1 ≤ i → p i = q i} ≤
        #(ULift.{u} (Fin (m + 1)) → B) := by
      refine mk_le_of_injective (f := fun p i => ⟨p.1 i.down, mem_iUnion.2 ⟨i, p.2.1 _ i.down.2⟩⟩) ?_
      intro p p' h
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : i < m + 1
      · exact congrArg Subtype.val (congrFun h ⟨⟨i, hi⟩⟩)
      · rw [p.2.2 i (not_lt.1 hi), p'.2.2 i (not_lt.1 hi)]
    refine lt_of_le_of_lt (b := ℵ_ (m : Ordinal.{u})) ?_ (aleph_lt_aleph.2 (by exact_mod_cast m.lt_succ_self))
    refine hle.trans ?_
    rw [← power_def]
    refine (power_le_power_right hB).trans ?_
    rw [mk_uLift, mk_fin, lift_natCast, power_natCast]
    exact power_nat_le hc

/-- The statement of `kuratowski` with the coordinates from `m` on fixed. -/
lemma kuratowski_aux (N : ℕ) (A : ℕ → Set T) (hA : ∀ i < N, #(A i) = ℵ_ i)
    (D : ℕ → Set (ℕ → T))
    (hD : ∀ i < N, ∀ p : ℕ → T, (∀ j < N, p j ∈ A j) → {t ∈ A i | update p i t ∈ D i}.Finite) :
    ∀ m ≤ N, ∀ q : ℕ → T, (∀ j < N, q j ∈ A j) →
      ∃ p : ℕ → T, (∀ j < N, p j ∈ A j) ∧ (∀ i, m ≤ i → p i = q i) ∧ ∀ i < m, p ∉ D i := by
  intro m
  induction m with
  | zero => exact fun _ q hq => ⟨q, hq, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    intro hm q hq
    let Q : Set (ℕ → T) := {p | (∀ i < m, p i ∈ A i) ∧ ∀ i, m ≤ i → p i = q i}
    have hQA : ∀ p ∈ Q, ∀ j < N, p j ∈ A j := by
      intro p hp j hj
      by_cases h : j < m
      · exact hp.1 j h
      · rw [hp.2 j (not_lt.1 h)]; exact hq j hj
    have hQ : #Q < ℵ_ (m : Ordinal.{u}) := mk_box_lt A m (fun i hi => (hA i (by omega)).le) q
    let bad : Set T := ⋃ p : Q, {t ∈ A m | update p.1 m t ∈ D m}
    have hbad : #bad < ℵ_ (m : Ordinal.{u}) := by
      have hfin : ∀ p : Q, {t ∈ A m | update p.1 m t ∈ D m}.Finite :=
        fun p => hD m (by omega) p.1 (hQA p.1 p.2)
      rcases lt_or_ge (#Q) ℵ₀ with h | h
      · have : Finite Q := mk_lt_aleph0_iff.1 h
        exact (mk_set_lt_aleph0_iff.2 (Set.finite_iUnion hfin)).trans_le (aleph0_le_aleph _)
      · refine lt_of_le_of_lt ?_ hQ
        refine (mk_iUnion_le_sum_mk).trans ((sum_le_sum _ (fun _ => #Q) fun p => ?_).trans ?_)
        · exact (mk_set_lt_aleph0_iff.2 (hfin p)).le.trans h
        · rw [sum_const', mul_eq_self h]
    obtain ⟨t, htA, ht⟩ : ∃ t ∈ A m, t ∉ bad := by
      by_contra hcon
      push Not at hcon
      have := mk_le_mk_of_subset (show A m ⊆ bad from hcon)
      rw [hA m (by omega)] at this
      exact absurd hbad (not_lt.2 this)
    obtain ⟨p, hpA, hpq, hpD⟩ := ih (by omega) (update q m t) (by
      intro j hj
      by_cases h : j = m
      · subst h; simpa using htA
      · simpa [h] using hq j hj)
    have hpm : p m = t := by simpa using hpq m le_rfl
    refine ⟨p, hpA, fun i hi => ?_, fun i hi => ?_⟩
    · simpa [show i ≠ m by omega] using hpq i (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact hpD i h
      · intro hmem
        refine ht (mem_iUnion.2 ⟨⟨update p i (q i), ?_, ?_⟩, htA, ?_⟩)
        · intro j hj
          simpa [hj.ne] using hpA j (by omega)
        · intro j hj
          by_cases h : j = i
          · subst h; simp
          · simpa [h] using hpq j hj
        · simpa [← hpm] using hmem

/-- A product of sets of cardinals `ℵ_0, …, ℵ_(N-1)` is not covered by `N` sets of which the `i`-th
has finite fibers in direction `i`. -/
theorem kuratowski (N : ℕ) (A : ℕ → Set T) (hA : ∀ i < N, #(A i) = ℵ_ i) (D : ℕ → Set (ℕ → T))
    (hD : ∀ i < N, ∀ p : ℕ → T, (∀ j < N, p j ∈ A j) → {t ∈ A i | update p i t ∈ D i}.Finite)
    (hT : Nonempty T) : ∃ p : ℕ → T, (∀ j < N, p j ∈ A j) ∧ ∀ i < N, p ∉ D i := by
  classical
  have hne : ∀ i < N, (A i).Nonempty := by
    intro i hi
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff, hA i hi]
    exact (aleph_pos _).ne'
  let q : ℕ → T := fun i => if h : i < N then (hne i h).some else hT.some
  obtain ⟨p, h1, -, h3⟩ := kuratowski_aux N A hA D hD N le_rfl q (by
    intro j hj
    simp only [q, hj, dite_eq_left]
    exact (hne j hj).some_mem)
  exact ⟨p, h1, h3⟩

end Clouds.Proofs
