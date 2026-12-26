/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LucchesiYounger.Basic

/-!
# The easy inequality and degenerate cases
-/

@[expose] public section

namespace LucchesiYounger

variable {V A : Type*} [Fintype V] [Fintype A] {tail head : A → V}

omit [Fintype V] in
/-- A family that respects the capacities has at most as many members as the weight of any dijoin.
-/
theorem IsPacking.card_le {ι : Type*} [Fintype ι] {w : A → ℕ} {X : ι → Set V}
    (hX : IsPacking tail head w X) {J : Finset A} (hJ : IsDijoin tail head J) :
    Fintype.card ι ≤ ∑ a ∈ J, w a := by
  classical
  calc Fintype.card ι = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i, ∑ a ∈ J, if a ∈ cut tail head (X i) then 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨a, haJ, ha⟩ := hJ _ (hX.1 i)
        have := Finset.single_le_sum
          (f := fun a => if a ∈ cut tail head (X i) then 1 else 0)
          (fun _ _ => Nat.zero_le _) haJ
        simpa only [ite_eq_left ha] using this
    _ = ∑ a ∈ J, familyLoad tail head X a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [familyLoad_eq_sum]
    _ ≤ ∑ a ∈ J, w a := Finset.sum_le_sum fun a _ => hX.2 a

omit [Fintype V] in
/-- The easy inequality, in the terms of `Challenge.lean`. -/
theorem weak_duality {w : A → ℕ} {J : Finset A} (hJ : IsDijoin tail head J)
    {k : ℕ} {X : Fin k → Set V} (hX : ∀ i, IsShore tail head (X i))
    (hw : ∀ a, load tail head X a ≤ w a) : k ≤ ∑ a ∈ J, w a := by
  simpa using IsPacking.card_le (X := X) ⟨hX, hw⟩ hJ

omit [Fintype V] in
/-- The set of all arcs is a dijoin. -/
theorem isDijoin_univ : IsDijoin tail head Finset.univ :=
  fun _ hX => hX.1.imp fun a ha => ⟨Finset.mem_univ a, ha⟩

omit [Fintype V] in
/-- A loop is in no cut. -/
theorem loop_notMem_cut {a : A} (h : tail a = head a) (X : Set V) :
    a ∉ cut tail head X := by
  simp [h]

omit [Fintype V] in
/-- If all arcs are loops, in particular if there are no arcs, there are no shores. -/
theorem not_isShore_of_loops (h : ∀ a, tail a = head a) (X : Set V) :
    ¬ IsShore tail head X :=
  fun ⟨⟨a, ha⟩, _⟩ => loop_notMem_cut (h a) X ha

omit [Fintype V] in
/-- If there are no shores, the empty set is a dijoin. -/
theorem isDijoin_empty_of_loops (h : ∀ a, tail a = head a) :
    IsDijoin tail head (∅ : Finset A) :=
  fun X hX => (not_isShore_of_loops h X hX).elim

omit [Fintype V] in
/-- The empty set is not a shore. -/
theorem not_isShore_empty : ¬ IsShore tail head (∅ : Set V) := by
  rintro ⟨⟨a, ha⟩, _⟩; simp at ha

omit [Fintype V] in
theorem not_isShore_univ : ¬ IsShore tail head (Set.univ : Set V) := by
  rintro ⟨⟨a, ha⟩, _⟩; simp at ha

omit [Fintype V] in
/-- A set that no arc enters or leaves is not a shore. -/
theorem not_isShore_of_union_of_components {X : Set V}
    (h : ∀ a, tail a ∈ X ↔ head a ∈ X) : ¬ IsShore tail head X := by
  rintro ⟨⟨a, ha⟩, _⟩
  rw [mem_cut] at ha
  exact ha.2 ((h a).1 ha.1)

omit [Fintype V] in
/-- A family that respects the capacities does not use an arc of weight zero. -/
theorem IsPacking.notMem_cut_of_weight_zero {ι : Type*} [Fintype ι] {w : A → ℕ}
    {X : ι → Set V} (hX : IsPacking tail head w X) {a : A} (ha : w a = 0) (i : ι) :
    a ∉ cut tail head (X i) := by
  classical
  intro hi
  have h := hX.2 a
  rw [ha, familyLoad_eq_sum] at h
  have := Finset.single_le_sum
    (f := fun i => if a ∈ cut tail head (X i) then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [ite_eq_left hi] at this
  exact absurd (this.trans (le_of_eq_of_le (by congr!) h)) (by decide)

omit [Fintype V] in
/-- If not even one cut fits in the capacities, the arcs of weight zero form a dijoin. -/
theorem isDijoin_weight_zero {w : A → ℕ}
    (h : ¬ ∃ X : Fin 1 → Set V, IsPacking tail head w X) :
    IsDijoin tail head (Finset.univ.filter fun a => w a = 0) := by
  classical
  intro X hX
  by_contra hno
  push Not at hno
  refine h ⟨fun _ => X, fun _ => hX, fun a => ?_⟩
  rw [familyLoad_eq_sum]
  by_cases ha : a ∈ cut tail head X
  · have : w a ≠ 0 := fun h0 => hno a (by simp [h0]) ha
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, ite_eq_left ha]
    simpa [Nat.one_le_iff_ne_zero] using this
  · simp only [ite_eq_right ha]; simp

end LucchesiYounger
