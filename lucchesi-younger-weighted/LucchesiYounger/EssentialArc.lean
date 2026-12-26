/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LucchesiYounger.Uncrossing
public import LucchesiYounger.Coloring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Pigeonhole

/-!
# An essential arc

If no arc is essential, take `w e` copies of a maximum family that saves one unit at `e`, for each
arc `e` of positive weight. Uncrossing and coloring the union with `∑ w - 1` colors gives a larger
family.
-/

@[expose] public section

namespace LucchesiYounger

variable {V A : Type*} [Fintype V] [Fintype A] {tail head : A → V}

omit [Fintype V] in
/-- A member whose cut contains `a` contributes to the load at `a`. -/
theorem familyLoad_pos {ι : Type*} [Fintype ι] {X : ι → Set V} {i : ι} {a : A}
    (h : a ∈ cut tail head (X i)) : 0 < familyLoad tail head X a := by
  classical
  unfold familyLoad
  exact Finset.card_pos.2 ⟨i, by simpa using h⟩

/-- `∑ₑ w(e) (w - χₑ)(a) = (W - 1) w(a)`, where `W = ∑ₑ w(e)`, written without subtraction. -/
theorem sum_mul_lower (w : A → ℕ) (a : A) :
    ∑ e, w e * lower w e a + w a = (∑ e, w e) * w a := by
  classical
  have h : ∀ e, w e * lower w e a + (if a = e then w a else 0) = w e * w a := by
    intro e
    unfold lower
    split_ifs with hae
    · subst hae
      cases w a <;> simp [Nat.mul_succ]
    · simp
  rw [Finset.sum_mul, ← Finset.sum_congr rfl fun e _ => h e, Finset.sum_add_distrib]
  simp

omit [Fintype V] in
/-- The load of the family formed by `w e` copies of each family `Y e`. -/
theorem familyLoad_copies (w : A → ℕ) {ν : ℕ} (Y : A → Fin ν → Set V) (a : A) :
    familyLoad tail head (fun p : (e : A) × (Fin (w e) × Fin ν) => Y p.1 p.2.2) a =
      ∑ e, w e * familyLoad tail head (Y e) a := by
  classical
  simp only [familyLoad_eq_sum, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  trans ∑ _x : Fin (w e), ∑ i, if a ∈ cut tail head (Y e i) then 1 else 0
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- If the maximum size of a family that respects `w` is `ν > 0`, then for some arc `e` of positive
weight no family of size `ν` respects the capacities `lower w e`. -/
theorem exists_essential_arc (w : A → ℕ) {ν : ℕ} (hν : 0 < ν)
    (X : Fin ν → Set V) (hX : IsPacking tail head w X)
    (hmax : ¬ ∃ Y : Fin (ν + 1) → Set V, IsPacking tail head w Y) :
    ∃ e, 0 < w e ∧ ¬ ∃ Y : Fin ν → Set V, IsPacking tail head (lower w e) Y := by
  classical
  by_contra hno
  have hall : ∀ e, ∃ Y : Fin ν → Set V, 0 < w e → IsPacking tail head (lower w e) Y := by
    intro e
    by_cases he : 0 < w e
    · by_contra h
      exact hno ⟨e, he, fun ⟨Y, hY⟩ => h ⟨Y, fun _ => hY⟩⟩
    · exact ⟨X, fun h => absurd h he⟩
  choose Y hY using hall
  -- there is an arc of positive weight
  obtain ⟨a₀, ha₀⟩ := (hX.1 ⟨0, hν⟩).1
  have hw₀ : 0 < w a₀ := (familyLoad_pos (X := X) ha₀).trans_le (hX.2 a₀)
  have hW : 0 < ∑ e, w e :=
    hw₀.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀))
  -- the family with multiplicities, indexed by `Fin`
  let ι := (e : A) × (Fin (w e) × Fin ν)
  let f := (Fintype.equivFin ι).symm
  let F₀ : ι → Set V := fun p => Y p.1 p.2.2
  have hcard : Fintype.card ι = (∑ e, w e) * ν := by
    simp [ι, Fintype.card_sigma, Finset.sum_mul]
  have hF : ∀ i, IsShore tail head ((F₀ ∘ f) i) := fun i =>
    (hY _ (Fin.pos (f i).2.1)).1 _
  have hload : ∀ a, familyLoad tail head (F₀ ∘ f) a ≤ ((∑ e, w e) - 1) * w a := by
    intro a
    rw [familyLoad_reindex f, familyLoad_copies w Y a]
    have h1 : ∑ e, w e * familyLoad tail head (Y e) a ≤ ∑ e, w e * lower w e a := by
      refine Finset.sum_le_sum fun e _ => ?_
      rcases Nat.eq_zero_or_pos (w e) with h | h
      · simp [h]
      · exact Nat.mul_le_mul_left _ ((hY e h).2 a)
    have h2 := sum_mul_lower w a
    rw [Nat.sub_mul, one_mul]
    omega
  obtain ⟨G, hG, hs, hc⟩ := uncross (F₀ ∘ f) hF
  have hk : 0 < (∑ e, w e) - 1 := by
    by_contra h
    let i₀ : Fin (Fintype.card ι) := f.symm ⟨a₀, ⟨0, hw₀⟩, ⟨0, hν⟩⟩
    obtain ⟨a, ha⟩ := (hF i₀).1
    have h1 := familyLoad_pos (X := F₀ ∘ f) ha
    have h2 := hload a
    rw [Nat.eq_zero_of_not_pos h, zero_mul] at h2
    omega
  obtain ⟨c, hcol⟩ := exists_coloring G hG hs w hk fun a => (hc a).trans_le (hload a)
  obtain ⟨t, ht⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := ν) c (by
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hW one_pos) hν)
  obtain ⟨g⟩ : Nonempty (Fin (ν + 1) ↪ {i // c i = t}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_subtype]; exact ht)
  exact hmax ⟨_, (hcol t).comp g.injective⟩

end LucchesiYounger
