/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Counterexamples to a conjecture on infinite hypergraphs

Conjecture 6.3 of J. P. Gollin and K. Heuer, *On the infinite Lucchesi–Younger conjecture I*,
arXiv:1909.08373v3, states: if a hypergraph `(V, E)` has only finite hyperedges and every finite
`F ⊆ E` lies in a finite `F' ⊆ E` such that `(V, F')` has the Kőnig property, then `(V, E)` has the
Kőnig property.

The hypergraph `H1`, due to L. Hollom and B. Randall Shaw, is a counterexample whose hyperedges have
at most three vertices. It simulates the hypergraph `ak` of R. Ahlswede and L. H. Khachatrian, a
simpler counterexample with hyperedges of unbounded size. Each hyperedge `e` of `ak` is replaced by
a gadget. With `k = |e|` and private vertices `L e j`, `R e j` for `j + 1 < k`, the gadget has the
edges `{L e j, R e j}` for `j + 1 < k`, and for each `j < k` an edge formed by the element `j` of
`e`, `L e j` (if `j + 1 < k`) and `R e (j - 1)` (if `0 < j`).

The last theorem is a special case of the infinite Lucchesi–Younger conjecture, which is
Conjecture 1.3 of the same paper, and of its nested version, Conjecture 1.5. Neither is decided
here.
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

/-! ### Compared statements -/

/-- **Conjecture 6.3 of Gollin and Heuer fails for hyperedges with at most three vertices.** The
hypergraph `H1` satisfies the hypothesis of the conjecture, but it lacks the Kőnig property. -/
theorem H1_counterexample : (∀ E ∈ H1.edgeSet, E.Finite ∧ E.Nonempty ∧ E.ncard ≤ 3) ∧
    Premise63 H1 ∧ ¬ Konig H1 := by
  sorry

/-- **The conjecture also fails for 3-uniform hypergraphs.** -/
theorem exists_uniform_counterexample : ∃ (α : Type) (H : Hypergraph α),
    (∀ E ∈ H.edgeSet, E.Finite ∧ E.ncard = 3) ∧ Premise63 H ∧ ¬ Konig H := by
  sorry

/-- Conjecture 6.3 of Gollin and Heuer is false. -/
theorem not_conjecture63 : ¬ Conjecture63 := by
  sorry

/-- A simpler counterexample, with hyperedges of unbounded size. The hypergraph `ak` has finite
character and satisfies the hypothesis of the conjecture, but it lacks the Kőnig property. -/
theorem ak_counterexample : FiniteCharacter ak ∧ Premise63 ak ∧ ¬ Konig ak := by
  sorry

end GollinHeuer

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

/-- Let `G` be a connected `d`-regular bipartite multigraph, with `1 ≤ d`, that is finite or
one-ended, with all edges directed from `A` to `Aᶜ`. Then every perfect matching forms an optimal
pair with the stars of the vertices of `A`, these stars are pairwise nested, and the edges can be
partitioned into `d` perfect matchings, each of which is a finitary dijoin. -/
theorem regular_bipartite (V E : Type) (tail head : E → V) (A : Set V) (d : ℕ) (_hd : 1 ≤ d)
    (hbip : ∀ e, tail e ∈ A ∧ head e ∉ A) (hconn : (underlying tail head).Connected)
    (hreg : IsRegular tail head d) (hend : FiniteOrOneEnded (underlying tail head)) :
    (∀ P, IsPerfectMatching tail head P → IsOptimalPair tail head P (star tail head '' A)) ∧
    (star tail head '' A).Pairwise (IsNested tail head) ∧
    ∃ M : Fin d → Set E,
      (∀ i, IsPerfectMatching tail head (M i) ∧ IsFinitaryDijoin tail head (M i)) ∧
      Pairwise (fun i j => Disjoint (M i) (M j)) ∧ ⋃ i, M i = Set.univ := by
  sorry

end InfiniteLucchesiYounger
