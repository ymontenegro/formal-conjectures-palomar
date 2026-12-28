/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# The conjecture and the counterexamples

Definitions from Section 6 of J. P. Gollin and K. Heuer, *On the infinite Lucchesi–Younger
conjecture I*, arXiv:1909.08373v3. They are repeated in `Challenge.lean`.

`Hypergraph α` is the structure of Mathlib: a set of vertices and a set of hyperedges contained in
it. As in the paper, the empty hyperedge is not excluded.
-/

@[expose] public section

namespace GollinHeuer

variable {α : Type*} (H : Hypergraph α)

/-- Finite character: no hyperedge contains infinitely many vertices. -/
def FiniteCharacter : Prop := ∀ E ∈ H.edgeSet, E.Finite

/-- A matching: a set of pairwise disjoint hyperedges. -/
def IsMatching (M : Set (Set α)) : Prop := M ⊆ H.edgeSet ∧ M.Pairwise Disjoint

/-- A cover: a set of vertices that meets every hyperedge. -/
def IsCover (A : Set α) : Prop := A ⊆ H.vertexSet ∧ ∀ E ∈ H.edgeSet, ∃ v ∈ E, v ∈ A

/-- An optimal pair: conditions (1)–(4) of the paper. -/
def IsOptimalPair (M : Set (Set α)) (A : Set α) : Prop :=
  IsMatching H M ∧ IsCover H A ∧ A ⊆ ⋃₀ M ∧ ∀ E ∈ M, (E ∩ A).encard = 1

/-- The Kőnig property. -/
def Konig : Prop := ∃ M A, IsOptimalPair H M A

/-- `(V, F)`: the vertices of `H` with the hyperedges in `F`. -/
def withEdges (F : Set (Set α)) (hF : F ⊆ H.edgeSet) : Hypergraph α where
  vertexSet := H.vertexSet
  edgeSet := F
  subset_vertexSet_of_mem_edgeSet' _ hE := H.subset_vertexSet_of_mem_edgeSet' (hF hE)

/-- `H[F] = (⋃ F, F)`, the subhypergraph used in Conjecture 6.2. -/
def sub (F : Set (Set α)) : Hypergraph α where
  vertexSet := ⋃₀ F
  edgeSet := F
  subset_vertexSet_of_mem_edgeSet' _ hE := Set.subset_sUnion_of_mem hE

/-- The hypothesis of Conjecture 6.3: every finite set `F` of hyperedges lies in a finite set
`F'` of hyperedges such that `(V, F')` has the Kőnig property. -/
def Premise63 {α : Type*} (H : Hypergraph α) : Prop :=
  ∀ F ⊆ H.edgeSet, F.Finite →
    ∃ (F' : Set (Set α)) (hF' : F' ⊆ H.edgeSet), F'.Finite ∧ F ⊆ F' ∧ Konig (withEdges H F' hF')

/-- Conjecture 6.3 of Gollin and Heuer. -/
def Conjecture63 : Prop :=
  ∀ (α : Type) (H : Hypergraph α), FiniteCharacter H → Premise63 H → Konig H

/-! ### The hypergraph of Ahlswede and Khachatrian -/

/-- The hypergraph of Ahlswede and Khachatrian: its vertices are the positive integers and its
hyperedges are the finite sets `E` with `|E| = min E`. -/
def ak : Hypergraph ℕ+ where
  vertexSet := Set.univ
  edgeSet := {E | E.Finite ∧ ∃ m : ℕ+, IsLeast E m ∧ E.ncard = m}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-! ### The hypergraph `H₁` -/

/-- `e` is a hyperedge of the hypergraph of Ahlswede and Khachatrian: `|e| = min e`. -/
def IsAK (e : Finset ℕ+) : Prop := ∃ h : e.Nonempty, e.card = (e.min' h : ℕ)

/-- The element of index `j` of `s` in increasing order, from `0`; the value is `1` if `j ≥ |s|`. -/
noncomputable def enum (s : Finset ℕ+) (j : ℕ) : ℕ+ :=
  if h : j < s.card then s.orderEmbOfFin rfl ⟨j, h⟩ else 1

/-- The vertices: the positive integers (`base`) and the private vertices of each gadget. -/
inductive Vtx : Type
  | base (v : ℕ+)
  | L (e : Finset ℕ+) (j : ℕ)
  | R (e : Finset ℕ+) (j : ℕ)

open Vtx

/-- The inner edge `j` of the gadget of `e`. -/
def inner (e : Finset ℕ+) (j : ℕ) : Set Vtx := {L e j, R e j}

/-- The outer edge `j` of the gadget of `e`: the element `j` of `e` with `L e j`, if `j + 1 < |e|`,
and `R e (j - 1)`, if `0 < j`. -/
def outer (e : Finset ℕ+) (j : ℕ) : Set Vtx :=
  {x | x = base (enum e j) ∨ (j + 1 < e.card ∧ x = L e j) ∨ ∃ i, i + 1 = j ∧ x = R e i}

/-- The hyperedges of `H₁`: the inner edges `j < |e| - 1` and the outer edges `j < |e|` of the
gadgets of all `e` with `|e| = min e`. -/
def edges1 : Set (Set Vtx) :=
  {E | ∃ e, IsAK e ∧ ((∃ j, j + 1 < e.card ∧ E = inner e j) ∨ ∃ j, j < e.card ∧ E = outer e j)}

/-- The hypergraph `H₁` of Hollom and Randall Shaw. Its vertices are those that lie in some
hyperedge. -/
def H1 : Hypergraph Vtx := sub edges1

end GollinHeuer
