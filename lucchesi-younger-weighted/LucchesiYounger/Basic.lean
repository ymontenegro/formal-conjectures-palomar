/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Definitions

`cut`, `IsShore`, `IsDijoin` and `load` are the definitions of `Challenge.lean`. The other
definitions are used in the proofs.
-/

@[expose] public section

namespace LucchesiYounger

variable {V A : Type*} [Fintype V] [Fintype A]

/-- The arcs that leave `X`. -/
noncomputable def cut (tail head : A → V) (X : Set V) : Finset A :=
  @Finset.filter A (fun a => tail a ∈ X ∧ head a ∉ X)
    (Classical.decPred _) Finset.univ

/-- `X` is the shore of a directed cut: no arc enters `X`, and at least one arc leaves it. Many
texts ask that `X` be nonempty and proper, and allow the cut to be empty. The two definitions agree
if the digraph is weakly connected. If it is not, a union of weak components is not a shore here. -/
def IsShore (tail head : A → V) (X : Set V) : Prop :=
  (cut tail head X).Nonempty ∧
  ∀ a, head a ∈ X → tail a ∈ X

/-- `J` meets every directed cut. Equivalently, contracting the arcs of `J` makes every weak
component of the digraph strongly connected; this equivalence is not proved here. -/
def IsDijoin (tail head : A → V) (J : Finset A) : Prop :=
  ∀ X, IsShore tail head X → ∃ a ∈ J, a ∈ cut tail head X

/-- The number of indices `i` such that the arc `a` leaves `X i`. -/
noncomputable def load {k : ℕ} (tail head : A → V)
    (X : Fin k → Set V) (a : A) : ℕ :=
  @Finset.card (Fin k) (@Finset.filter (Fin k)
    (fun i => a ∈ cut tail head (X i)) (Classical.decPred _) Finset.univ)

/-- `load` for a family with any finite index type. For `Fin k` it is `load` by definition. -/
noncomputable def familyLoad {ι : Type*} [Fintype ι] (tail head : A → V)
    (X : ι → Set V) (a : A) : ℕ :=
  @Finset.card ι (@Finset.filter ι
    (fun i => a ∈ cut tail head (X i)) (Classical.decPred _) Finset.univ)

/-- A family of shores, with repetitions allowed, that respects the capacities `w`. -/
def IsPacking {ι : Type*} [Fintype ι] (tail head : A → V) (w : A → ℕ)
    (X : ι → Set V) : Prop :=
  (∀ i, IsShore tail head (X i)) ∧ ∀ a, familyLoad tail head X a ≤ w a

/-- For any two members, one contains the other, or their intersection or their union has an empty
cut. The last two conditions replace disjointness and covering `V`, so that disconnected digraphs
need no separate treatment. -/
def CrossFree {ι : Type*} (tail head : A → V) (X : ι → Set V) : Prop :=
  ∀ i j, X i ⊆ X j ∨ X j ⊆ X i ∨
    cut tail head (X i ∩ X j) = ∅ ∨ cut tail head (X i ∪ X j) = ∅

open Classical in
/-- The capacities `w` with one unit less at `e`. -/
noncomputable def lower (w : A → ℕ) (e : A) : A → ℕ :=
  fun a => if a = e then w a - 1 else w a

omit [Fintype V] in
@[simp] theorem mem_cut {tail head : A → V} {X : Set V} {a : A} :
    a ∈ cut tail head X ↔ tail a ∈ X ∧ head a ∉ X := by
  simp [cut]

omit [Fintype V] in
theorem load_eq_familyLoad {k : ℕ} (tail head : A → V) (X : Fin k → Set V) :
    load tail head X = familyLoad tail head X := rfl

omit [Fintype V] in
open Classical in
theorem familyLoad_eq_sum {ι : Type*} [Fintype ι] (tail head : A → V) (X : ι → Set V) (a : A) :
    familyLoad tail head X a = ∑ i, if a ∈ cut tail head (X i) then 1 else 0 := by
  unfold familyLoad; rw [Finset.card_filter]; congr!

omit [Fintype V] in
open Classical in
theorem familyLoad_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ ≃ ι)
    (tail head : A → V) (X : ι → Set V) (a : A) :
    familyLoad tail head (X ∘ f) a = familyLoad tail head X a := by
  rw [familyLoad_eq_sum, familyLoad_eq_sum]
  exact f.sum_comp fun i => if a ∈ cut tail head (X i) then 1 else 0

omit [Fintype V] in
/-- Restricting a family to some of its indices does not increase the load. -/
theorem familyLoad_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (tail head : A → V) (X : ι → Set V) (a : A) :
    familyLoad tail head (X ∘ f) a ≤ familyLoad tail head X a := by
  classical
  unfold familyLoad
  exact Finset.card_le_card_of_injOn f (by intro i; simp) hf.injOn

omit [Fintype V] in
theorem IsPacking.comp {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) {tail head : A → V} {w : A → ℕ} {X : ι → Set V}
    (h : IsPacking tail head w X) : IsPacking tail head w (X ∘ f) :=
  ⟨fun i => h.1 (f i), fun a => (familyLoad_comp_le hf _ _ _ a).trans (h.2 a)⟩

end LucchesiYounger
