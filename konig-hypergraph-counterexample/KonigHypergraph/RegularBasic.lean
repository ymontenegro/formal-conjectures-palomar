/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Dicuts, optimal pairs and regular digraphs

Definitions for the infinite Lucchesi–Younger conjecture, from J. P. Gollin and K. Heuer,
arXiv:1909.08373v3, Sections 1 and 2. They are repeated in `Challenge.lean`.
-/

@[expose] public section

namespace InfiniteLucchesiYounger

/-- `B` is a dicut of the digraph `(tail, head)`. -/
def IsDicut {V E : Type} (tail head : E → V) (B : Set E) : Prop :=
  ∃ X : Set V, B = {e | tail e ∈ X ∧ head e ∉ X} ∧ ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X)

/-- The underlying simple graph of the digraph `(tail, head)`. -/
def underlying {V E : Type} (tail head : E → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e, tail e = u ∧ head e = v

/-- `F` is a finitary dijoin: it meets every non-empty finite dicut. -/
def IsFinitaryDijoin {V E : Type} (tail head : E → V) (F : Set E) : Prop :=
  ∀ B : Set E, IsDicut tail head B → B.Finite → B.Nonempty → (F ∩ B).Nonempty

/-- `(F, 𝓑)` is an optimal pair. -/
def IsOptimalPair {V E : Type} (tail head : E → V) (F : Set E) (𝓑 : Set (Set E)) : Prop :=
  (∀ B ∈ 𝓑, IsDicut tail head B ∧ B.Finite) ∧ 𝓑.PairwiseDisjoint id ∧
    IsFinitaryDijoin tail head F ∧ F ⊆ ⋃₀ 𝓑 ∧ ∀ B ∈ 𝓑, (F ∩ B).ncard = 1

/-- The star `δ(v)`: the edges incident with `v`. -/
def star {V E : Type} (tail head : E → V) (v : V) : Set E := {e | tail e = v ∨ head e = v}

/-- Every vertex is incident with exactly `d` edges, counting parallel edges. -/
def IsRegular {V E : Type} (tail head : E → V) (d : ℕ) : Prop :=
  ∀ v, (star tail head v).encard = d

/-- Every vertex is incident with exactly one edge of `P`. -/
def IsPerfectMatching {V E : Type} (tail head : E → V) (P : Set E) : Prop :=
  ∀ v, ∃! e, e ∈ P ∧ e ∈ star tail head v

/-- Finite, or with exactly one end in the sense of `SimpleGraph.end`. -/
def FiniteOrOneEnded {V : Type} (G : SimpleGraph V) : Prop :=
  Finite V ∨ G.end.encard = 1

/-- Two dicuts are nested if they have shores `X` and `X'` such that one of `X`, `Xᶜ` is comparable
with one of `X'`, `X'ᶜ`. -/
def IsNested {V E : Type} (tail head : E → V) (B B' : Set E) : Prop :=
  ∃ X X' : Set V, (B = {e | tail e ∈ X ∧ head e ∉ X} ∧ ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X)) ∧
    (B' = {e | tail e ∈ X' ∧ head e ∉ X'} ∧ ∀ e, ¬ (tail e ∉ X' ∧ head e ∈ X')) ∧
    (X ⊆ X' ∨ X' ⊆ X ∨ X ⊆ X'ᶜ ∨ X'ᶜ ⊆ X)

end InfiniteLucchesiYounger
