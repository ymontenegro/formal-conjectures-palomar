/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigHypergraph.Bounded
public import KonigHypergraph.Uniform
public import KonigHypergraph.Regular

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

The compared statements are those of `Challenge.lean`.
-/

@[expose] public section

namespace GollinHeuer

/-- **Conjecture 6.3 of Gollin and Heuer fails for hyperedges with at most three vertices.** The
hypergraph `H1` satisfies the hypothesis of the conjecture, but it lacks the Kőnig property. -/
theorem H1_counterexample : (∀ E ∈ H1.edgeSet, E.Finite ∧ E.Nonempty ∧ E.ncard ≤ 3) ∧
    Premise63 H1 ∧ ¬ Konig H1 := by
  exact ⟨fun _ hE => H1_edge hE, H1_premise, H1_not_konig⟩

/-- **The conjecture also fails for 3-uniform hypergraphs.** -/
theorem exists_uniform_counterexample : ∃ (α : Type) (H : Hypergraph α),
    (∀ E ∈ H.edgeSet, E.Finite ∧ E.ncard = 3) ∧ Premise63 H ∧ ¬ Konig H := by
  have : Nonempty Vtx := ⟨Vtx.base 1⟩
  refine ⟨_, filled H1, ?_, filled_premise H1_premise, fun h =>
    H1_not_konig (konig_of_filled (fun _ hE => (H1_edge hE).2.1) h)⟩
  rintro _ ⟨E, hE, rfl⟩
  exact fill_ncard (H1_edge hE).1 (H1_edge hE).2.2

/-- Conjecture 6.3 of Gollin and Heuer is false. -/
theorem not_conjecture63 : ¬ Conjecture63 := by
  exact fun h => ak_not_konig (h ℕ+ ak ak_finiteCharacter ak_premise)

/-- A simpler counterexample, with hyperedges of unbounded size. The hypergraph `ak` has finite
character and satisfies the hypothesis of the conjecture, but it lacks the Kőnig property. -/
theorem ak_counterexample : FiniteCharacter ak ∧ Premise63 ak ∧ ¬ Konig ak := by
  exact ⟨ak_finiteCharacter, ak_premise, ak_not_konig⟩

end GollinHeuer

namespace InfiniteLucchesiYounger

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
  obtain ⟨h, hM⟩ := regular_bipartite_optimal V E tail head A d _hd hbip hconn hreg hend
  exact ⟨h, stars_nested hbip, hM⟩

end InfiniteLucchesiYounger
