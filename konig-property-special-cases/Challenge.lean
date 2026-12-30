/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Special cases of a conjecture on the Kőnig property of infinite hypergraphs

Conjecture 6.2 of J. P. Gollin and K. Heuer, *On the infinite Lucchesi–Younger conjecture I*,
arXiv:1909.08373v3, states: if a hypergraph has only finite hyperedges and every finite
subhypergraph has the Kőnig property, then the hypergraph has the Kőnig property.

It is proved here when the intersection graph of the hyperedges is the incomparability graph of a
partial order, the comparability graph of a partial order, or a chordal graph. The three cases
follow from three theorems on orders and graphs, for elements that lie in finitely many maximal
antichains, chains or cliques. The conjecture itself is not decided.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

/-- A graph is chordal if it has no induced cycle of length at least four. -/
def IsChordal {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g G)

/-! ### Hypergraphs, after Section 6 of Gollin and Heuer -/

section Definitions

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

/-- `H[F] = (⋃ F, F)`, the subhypergraph with the hyperedges in `F`. -/
def sub (F : Set (Set α)) : Hypergraph α where
  vertexSet := ⋃₀ F
  edgeSet := F
  subset_vertexSet_of_mem_edgeSet' _ hE := Set.subset_sUnion_of_mem hE

/-- The hypothesis of Conjecture 6.2: every finite subhypergraph has the Kőnig property. -/
def Premise62 : Prop := ∀ F ⊆ H.edgeSet, F.Finite → Konig (sub F)

/-- The intersection graph: its vertices are the hyperedges, and two different hyperedges are
adjacent when they have a common vertex. -/
def intersectionGraph : SimpleGraph H.edgeSet :=
  SimpleGraph.fromRel fun E F => (E.1 ∩ F.1).Nonempty

end Definitions

/-! ### Compared statements -/

/-- **Orders.** If every element of a partial order lies in finitely many maximal antichains, there
are a chain `C` and a partition of the order into antichains, each with exactly one element of `C`.
The antichains may be infinite. If the order is empty, `C` and the partition are empty. -/
theorem exists_chain_antichain_partition {P : Type u} [PartialOrder P]
    (h : ∀ x : P, {A : Set P | IsMaxAntichain (· ≤ ·) A ∧ x ∈ A}.Finite) :
    ∃ (C : Set P) (𝒜 : Set (Set P)),
      IsChain (· ≤ ·) C ∧
      (∀ A ∈ 𝒜, IsAntichain (· ≤ ·) A) ∧
      (∅ ∉ 𝒜 ∧ ∀ x : P, ∃! A, A ∈ 𝒜 ∧ x ∈ A) ∧
      ∀ A ∈ 𝒜, ∃! c, c ∈ A ∧ c ∈ C := by
  sorry

/-- **Orders, dual form.** If every element of a partial order lies in finitely many maximal chains,
there are an antichain `A` and a partition of the order into chains, each with exactly one element
of `A`. The chains may be infinite. -/
theorem exists_antichain_chain_partition {P : Type u} [PartialOrder P]
    (h : ∀ x : P, {K : Set P | IsMaxChain (· ≤ ·) K ∧ x ∈ K}.Finite) :
    ∃ (A : Set P) (𝒞 : Set (Set P)),
      IsAntichain (· ≤ ·) A ∧
      (∀ K ∈ 𝒞, IsChain (· ≤ ·) K) ∧
      (∅ ∉ 𝒞 ∧ ∀ x : P, ∃! K, K ∈ 𝒞 ∧ x ∈ K) ∧
      ∀ K ∈ 𝒞, ∃! a, a ∈ K ∧ a ∈ A := by
  sorry

/-- **Chordal graphs.** If every vertex of a chordal graph lies in finitely many maximal cliques,
there are an independent set `I` and a partition of the vertices into cliques, each with exactly one
vertex of `I`. The cliques may be infinite. -/
theorem exists_indepSet_clique_partition {V : Type u} (G : SimpleGraph V) (hG : IsChordal G)
    (h : ∀ v : V, {K : Set V | Maximal (fun S => G.IsClique S) K ∧ v ∈ K}.Finite) :
    ∃ (I : Set V) (𝒞 : Set (Set V)),
      G.IsIndepSet I ∧
      (∀ K ∈ 𝒞, G.IsClique K) ∧
      (∅ ∉ 𝒞 ∧ ∀ v : V, ∃! K, K ∈ 𝒞 ∧ v ∈ K) ∧
      ∀ K ∈ 𝒞, ∃! a, a ∈ K ∧ a ∈ I := by
  sorry

/-- **Conjecture 6.2 for incomparability graphs.** The conjecture holds if, for some partial order
`o` on the hyperedges, two different hyperedges meet exactly when they are incomparable. The order
is arbitrary and is written `o.le`, because `≤` between hyperedges would mean inclusion of sets. -/
theorem konig_of_incomparability {α : Type u} (H : Hypergraph α) (hfin : FiniteCharacter H)
    (hK : Premise62 H) (o : PartialOrder H.edgeSet)
    (ho : ∀ E F : H.edgeSet, E ≠ F → ((E.1 ∩ F.1).Nonempty ↔ ¬ o.le E F ∧ ¬ o.le F E)) :
    Konig H := by
  sorry

/-- **Conjecture 6.2 for comparability graphs.** The conjecture holds if, for some partial order `o`
on the hyperedges, two different hyperedges meet exactly when they are comparable. The order is
arbitrary and is written `o.le`, because `≤` between hyperedges would mean inclusion of sets. -/
theorem konig_of_comparability {α : Type u} (H : Hypergraph α) (hfin : FiniteCharacter H)
    (hK : Premise62 H) (o : PartialOrder H.edgeSet)
    (ho : ∀ E F : H.edgeSet, E ≠ F → ((E.1 ∩ F.1).Nonempty ↔ o.le E F ∨ o.le F E)) :
    Konig H := by
  sorry

/-- **Conjecture 6.2 for chordal graphs.** The conjecture holds if the intersection graph of the
hyperedges is chordal. -/
theorem konig_of_chordal {α : Type u} (H : Hypergraph α) (hfin : FiniteCharacter H)
    (hK : Premise62 H) (hG : IsChordal (intersectionGraph H)) :
    Konig H := by
  sorry

end KonigSpecialCases
