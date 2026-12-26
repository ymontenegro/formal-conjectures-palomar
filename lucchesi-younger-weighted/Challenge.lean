/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# The weighted Lucchesi–Younger theorem

A finite directed multigraph is given by finite types `V` of vertices and `A` of arcs, and functions
`tail head : A → V`. Loops and parallel arcs are allowed, and the digraph need not be connected.

A directed cut is a nonempty set formed by all the arcs that leave a set `X` of vertices that no arc
enters. A dijoin is a set of arcs that meets every directed cut. For weights `w : A → ℕ`, the
minimum weight of a dijoin is the maximum number of directed cuts, with repetitions allowed, such
that each arc `a` is in at most `w a` of them. For `w = 1` this is the theorem of Lucchesi and
Younger (1978): the minimum size of a dijoin is the maximum number of pairwise disjoint directed
cuts.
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

/-- **The weighted Lucchesi–Younger theorem.** There are a dijoin `J` and a family of `k` directed
cuts, given by their shores and with repetitions allowed, such that each arc `a` is in at most `w a`
cuts of the family and the weight of `J` is `k`. By the easy inequality both are optimal, as stated
in `weighted_min_max`. -/
theorem weighted (tail head : A → V) (w : A → ℕ) :
    ∃ (J : Finset A) (k : ℕ) (X : Fin k → Set V),
      IsDijoin tail head J ∧
      (∀ i, IsShore tail head (X i)) ∧
      (∀ a, load tail head X a ≤ w a) ∧
      (∑ a ∈ J, w a) = k := by
  sorry

/-- The min-max form: the minimum weight of a dijoin is the maximum size of a family of directed
cuts in which each arc `a` is at most `w a` times. Both are attained. -/
theorem weighted_min_max (tail head : A → V) (w : A → ℕ) :
    ∃ m : ℕ,
      IsLeast {c | ∃ J : Finset A, IsDijoin tail head J ∧ (∑ a ∈ J, w a) = c} m ∧
      IsGreatest {k | ∃ X : Fin k → Set V, (∀ i, IsShore tail head (X i)) ∧
        ∀ a, load tail head X a ≤ w a} m := by
  sorry

/-- **The Lucchesi–Younger theorem.** The minimum size of a dijoin is the maximum number of pairwise
disjoint directed cuts. -/
theorem unweighted (tail head : A → V) :
    ∃ m : ℕ,
      IsLeast {c | ∃ J : Finset A, IsDijoin tail head J ∧ J.card = c} m ∧
      IsGreatest {k | ∃ X : Fin k → Set V, (∀ i, IsShore tail head (X i)) ∧
        Pairwise fun i j => Disjoint (cut tail head (X i)) (cut tail head (X j))} m := by
  sorry

end LucchesiYounger
