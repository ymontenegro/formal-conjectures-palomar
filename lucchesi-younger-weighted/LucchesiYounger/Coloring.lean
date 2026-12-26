/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LucchesiYounger.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Coloring a cross-free family

The members whose cut contains a given arc form a chain, and `height` takes consecutive values on
it. The color of a member is its height modulo the number of colors.
-/

@[expose] public section

namespace LucchesiYounger

variable {V A ι : Type*} [Fintype A] [Fintype ι] [LinearOrder ι]
  {tail head : A → V}

/-- Strict inclusion of the members of the family, with equal members ordered by their index. -/
def Precedes (F : ι → Set V) (i j : ι) : Prop :=
  F i ⊆ F j ∧ (F i ≠ F j ∨ i < j)

omit [Fintype ι] in
private theorem precedes_irrefl (F : ι → Set V) (i : ι) : ¬ Precedes F i i := by
  simp [Precedes]

omit [Fintype ι] in
private theorem precedes_trans {F : ι → Set V} {i j l : ι}
    (hij : Precedes F i j) (hjl : Precedes F j l) : Precedes F i l := by
  refine ⟨hij.1.trans hjl.1, ?_⟩
  by_cases he : F i = F l
  · have heij : F i = F j := Set.Subset.antisymm hij.1 (by simpa [he] using hjl.1)
    have hejl : F j = F l := heij.symm.trans he
    exact Or.inr (lt_trans (hij.2.resolve_left (not_not.mpr heij))
      (hjl.2.resolve_left (not_not.mpr hejl)))
  · exact Or.inl he

omit [Fintype ι] in
private theorem precedes_total {F : ι → Set V} {i j : ι} (hij : i ≠ j)
    (hsub : F i ⊆ F j ∨ F j ⊆ F i) : Precedes F i j ∨ Precedes F j i := by
  by_cases he : F i = F j
  · rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl ⟨he.subset, Or.inr h⟩
    · exact Or.inr ⟨he.symm.subset, Or.inr h⟩
  · exact hsub.elim (fun h => Or.inl ⟨h, Or.inl he⟩)
      (fun h => Or.inr ⟨h, Or.inl (Ne.symm he)⟩)

open Classical in
noncomputable def height (tail head : A → V) (F : ι → Set V) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => Precedes F i j ∨ cut tail head (F i ∪ F j) = ∅).card

open Classical in
noncomputable def rank (tail head : A → V) (F : ι → Set V) (a : A) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => a ∈ cut tail head (F j) ∧ Precedes F i j).card

open Classical in
noncomputable def baseHeight (head : A → V) (F : ι → Set V) (a : A) : ℕ :=
  (Finset.univ.filter fun j => head a ∈ F j).card

omit [Fintype ι] [LinearOrder ι] in
private theorem nested {F : ι → Set V} (hs : CrossFree tail head F)
    {a : A} {i j : ι} (hi : a ∈ cut tail head (F i))
    (hj : a ∈ cut tail head (F j)) : F i ⊆ F j ∨ F j ⊆ F i := by
  have hi' := mem_cut.mp hi
  have hj' := mem_cut.mp hj
  have hint : a ∈ cut tail head (F i ∩ F j) :=
    mem_cut.mpr ⟨⟨hi'.1, hj'.1⟩, fun h => hi'.2 h.1⟩
  have hun : a ∈ cut tail head (F i ∪ F j) :=
    mem_cut.mpr ⟨Or.inl hi'.1, fun h => h.elim hi'.2 hj'.2⟩
  rcases hs i j with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp [h] at hint
  · simp [h] at hun

omit [Fintype ι] in
/-- Apart from the members whose cut contains `a`, the members counted in the height of `i` are
those that contain the head of `a`. They do not depend on `i`. -/
private theorem precedes_or_union_iff {F : ι → Set V}
    (hF : ∀ i, IsShore tail head (F i)) (hs : CrossFree tail head F)
    {a : A} {i : ι} (hi : a ∈ cut tail head (F i)) (j : ι) :
    (Precedes F i j ∨ cut tail head (F i ∪ F j) = ∅) ↔
      head a ∈ F j ∨ (a ∈ cut tail head (F j) ∧ Precedes F i j) := by
  have hi' := mem_cut.mp hi
  by_cases hh : head a ∈ F j
  · have ht := (hF j).2 a hh
    have hint : a ∈ cut tail head (F i ∩ F j) :=
      mem_cut.mpr ⟨⟨hi'.1, ht⟩, fun h => hi'.2 h.1⟩
    have hnot : ¬ F j ⊆ F i := fun h => hi'.2 (h hh)
    have hp : Precedes F i j ∨ cut tail head (F i ∪ F j) = ∅ := by
      rcases hs i j with h | h | h | h
      · exact Or.inl ⟨h, Or.inl (fun he => hnot he.symm.subset)⟩
      · exact (hnot h).elim
      · simp [h] at hint
      · exact Or.inr h
    exact iff_of_true hp (Or.inl hh)
  · have hun : a ∈ cut tail head (F i ∪ F j) :=
      mem_cut.mpr ⟨Or.inl hi'.1, fun h => h.elim hi'.2 hh⟩
    have hne : cut tail head (F i ∪ F j) ≠ ∅ :=
      Finset.ne_empty_of_mem hun
    constructor
    · intro hp
      have hp' := hp.resolve_right hne
      exact Or.inr ⟨mem_cut.mpr ⟨hp'.1 hi'.1, hh⟩, hp'⟩
    · intro hp
      exact Or.inl ((hp.resolve_left hh).2)

theorem height_eq_base_add_rank {F : ι → Set V}
    (hF : ∀ i, IsShore tail head (F i)) (hs : CrossFree tail head F)
    {a : A} {i : ι} (hi : a ∈ cut tail head (F i)) :
    height tail head F i = baseHeight head F a + rank tail head F a i := by
  classical
  simp only [height, baseHeight, rank, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hp := precedes_or_union_iff hF hs hi j
  have hnot : head a ∈ F j → a ∉ cut tail head (F j) :=
    fun h hc => (mem_cut.mp hc).2 h
  by_cases hh : head a ∈ F j <;>
    by_cases hc : a ∈ cut tail head (F j) <;>
    by_cases hr : Precedes F i j <;> simp_all

theorem rank_lt_load {F : ι → Set V} {a : A} {i : ι}
    (hi : a ∈ cut tail head (F i)) :
    rank tail head F a i < familyLoad tail head F a := by
  classical
  have hload : familyLoad tail head F a =
      (Finset.univ.filter fun j => a ∈ cut tail head (F j)).card := by
    unfold familyLoad
    congr 1
    ext j
    simp
  rw [hload]
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  · intro he
    have him : i ∈ Finset.univ.filter (fun j => a ∈ cut tail head (F j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [← he] at him
    exact precedes_irrefl F i (Finset.mem_filter.mp him).2.2

private theorem rank_lt_of_precedes {F : ι → Set V} {a : A} {i j : ι}
    (hj : a ∈ cut tail head (F j)) (hij : Precedes F i j) :
    rank tail head F a j < rank tail head F a i := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨_, hc, hr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, precedes_trans hij hr⟩
  · intro he
    have hjm : j ∈ Finset.univ.filter (fun l => a ∈ cut tail head (F l) ∧
        Precedes F i l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hij⟩
    rw [← he] at hjm
    exact precedes_irrefl F j (Finset.mem_filter.mp hjm).2.2

theorem rank_injective {F : ι → Set V} (hs : CrossFree tail head F) {a : A}
    {i j : ι} (hi : a ∈ cut tail head (F i)) (hj : a ∈ cut tail head (F j))
    (he : rank tail head F a i = rank tail head F a j) : i = j := by
  by_contra hij
  rcases precedes_total hij (nested hs hi hj) with h | h
  · exact (ne_of_lt (rank_lt_of_precedes hj h)) he.symm
  · exact (ne_of_lt (rank_lt_of_precedes hi h)) he

/-- If the cuts of a cross-free family contain each arc `a` at most `k * w a` times, the family can
be colored with `k` colors so that each color class respects the capacities `w`. -/
theorem exists_coloring (F : ι → Set V)
    (hF : ∀ i, IsShore tail head (F i)) (hs : CrossFree tail head F) (w : A → ℕ)
    {k : ℕ} (hk : 0 < k) (hw : ∀ a, familyLoad tail head F a ≤ k * w a) :
    ∃ c : ι → Fin k, ∀ t, IsPacking tail head w (fun i : {i // c i = t} => F i) := by
  classical
  let c : ι → Fin k := fun i => ⟨height tail head F i % k, Nat.mod_lt _ hk⟩
  refine ⟨c, fun t => ⟨fun i => hF i, fun a => ?_⟩⟩
  let s : Finset {i // c i = t} := Finset.univ.filter fun i => a ∈ cut tail head (F i)
  let q : {i // c i = t} → ℕ := fun i => rank tail head F a i / k
  have hsload : familyLoad tail head (fun i : {i // c i = t} => F i) a = s.card := by
    unfold familyLoad s
    congr 1
    ext i
    simp
  rw [hsload]
  calc
    s.card ≤ (Finset.range (w a)).card := by
      apply Finset.card_le_card_of_injOn q
      · intro i hi
        have hcut : a ∈ cut tail head (F i) := (Finset.mem_filter.mp hi).2
        have hr := (rank_lt_load hcut).trans_le (hw a)
        apply Finset.mem_range.mpr
        exact (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [Nat.mul_comm] using hr)
      · intro i hi j hj hq
        have hic : a ∈ cut tail head (F i) := (Finset.mem_filter.mp hi).2
        have hjc : a ∈ cut tail head (F j) := (Finset.mem_filter.mp hj).2
        apply Subtype.ext
        apply rank_injective hs hic hjc
        have him : height tail head F i % k = t.val := congrArg Fin.val i.property
        have hjm : height tail head F j % k = t.val := congrArg Fin.val j.property
        have hm : Nat.ModEq k (height tail head F i) (height tail head F j) :=
          him.trans hjm.symm
        rw [height_eq_base_add_rank hF hs hic, height_eq_base_add_rank hF hs hjc] at hm
        have hrm := Nat.ModEq.add_left_cancel' (baseHeight head F a) hm
        change rank tail head F a i % k = rank tail head F a j % k at hrm
        change rank tail head F a i / k = rank tail head F a j / k at hq
        have hri := Nat.mod_add_div (rank tail head F a i) k
        have hrj := Nat.mod_add_div (rank tail head F a j) k
        rw [hrm, hq] at hri
        exact hri.symm.trans hrj
    _ = w a := Finset.card_range _

end LucchesiYounger
