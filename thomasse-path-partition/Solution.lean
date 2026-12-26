/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ThomassePaths.Corollaries
public import ThomassePaths.Optimal

/-!
# Covering a strong digraph by `α - 1` disjoint paths

The theorem of Gallai and Milgram partitions the vertices of a finite digraph with stability number
`α` into `α` directed paths. Las Vergnas conjectured that a strongly connected digraph with `α ≥ 2`
has a spanning arborescence with at most `α - 1` leaves, and hence a partition into `α - 1` directed
paths. S. Thomassé proved the conjecture in *Covering a strong digraph by `α - 1` disjoint paths: a
proof of Las Vergnas' conjecture*, J. Combin. Theory Ser. B 83 (2001), 331–333.

The proofs are in the library `ThomassePaths`.

Digraphs are finite and may have loops and arcs in both directions. A digraph is strong when every
vertex is reachable from every other one. The stability number `α` is the largest size of a set of
vertices with no arc between two distinct elements. It is written
`D.toSimpleGraphInclusive.indepNum`, the independence number of the simple graph that joins two
distinct vertices when there is an arc between them in some direction.
-/

public section

open Relation

namespace Thomasse

/-- **Theorem of Thomassé (2001), conjectured by Las Vergnas.** A strong digraph with stability
number `α ≥ 2` has a spanning arborescence with at most `α - 1` leaves.

The root is `r`. Every other vertex `v` has the single parent `p v`, joined to it by an arc of `D`,
and iterating `p` from any vertex reaches `r`. The value `p r = r` is a convention and does not
count as an arc. The leaves are the vertices that are not the parent of any vertex other than
`r`. -/
theorem arborescence {V : Type*} [Fintype V] (D : Digraph V)
    (hstrong : ∀ u v, ReflTransGen D.Adj u v) (hα : 2 ≤ D.toSimpleGraphInclusive.indepNum) :
    ∃ (r : V) (p : V → V), p r = r ∧ (∀ v, v ≠ r → D.Adj (p v) v) ∧
      (∀ v, ∃ n : ℕ, p^[n] v = r) ∧
      {v | ∀ w, w ≠ r → p w ≠ v}.ncard ≤ D.toSimpleGraphInclusive.indepNum - 1 := by
  obtain ⟨S, -, hS⟩ := exists_card_eq_indepNum D
  obtain ⟨v, -⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty V := ⟨v⟩
  exact arborescence_of_card_le D hstrong _ (by omega) fun S hS =>
    (card_le_indepNum D S hS).trans (by omega)

/-- **Partition into paths** (Thomassé, Corollary 2.2). The vertices of a strong digraph with
stability number `α ≥ 2` can be partitioned into exactly `α - 1` nonempty directed paths.

Each path is the list of its vertices, with an arc of `D` from each entry to the next. The
concatenation `P.flatten` has no repeated entry and contains every vertex, so each vertex occurs
exactly once and in only one path. -/
theorem path_partition {V : Type*} [Fintype V] (D : Digraph V)
    (hstrong : ∀ u v, ReflTransGen D.Adj u v) (hα : 2 ≤ D.toSimpleGraphInclusive.indepNum) :
    ∃ P : List (List V), P.length = D.toSimpleGraphInclusive.indepNum - 1 ∧
      (∀ l ∈ P, l ≠ [] ∧ l.IsChain D.Adj) ∧ P.flatten.Nodup ∧ ∀ v, v ∈ P.flatten := by
  obtain ⟨S, -, hS⟩ := exists_card_eq_indepNum D
  obtain ⟨v, -⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty V := ⟨v⟩
  have := S.card_le_univ
  exact path_partition_of_card_le D hstrong _ (by omega)
    (fun S hS => (card_le_indepNum D S hS).trans (by omega)) _ le_rfl (by omega)

/-- **The bound `α - 1` is optimal for `α ≥ 2`.** For every `a ≥ 1` there is a strong digraph with
stability number `a` in which every spanning arborescence has at least `a - 1` leaves and every
partition into directed paths has at least `a - 1` paths. For `a = 1` these lower bounds are `0` and
carry no information, since there is always at least one leaf and one path. -/
theorem bound_optimal (a : ℕ) (ha : 1 ≤ a) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V), (∀ u v, ReflTransGen D.Adj u v) ∧
      D.toSimpleGraphInclusive.indepNum = a ∧
      (∀ (r : V) (p : V → V), p r = r → (∀ v, v ≠ r → D.Adj (p v) v) →
        (∀ v, ∃ n : ℕ, p^[n] v = r) → a - 1 ≤ {v | ∀ w, w ≠ r → p w ≠ v}.ncard) ∧
      ∀ P : List (List V), (∀ l ∈ P, l.IsChain D.Adj) → P.flatten.Nodup →
        (∀ v, v ∈ P.flatten) → a - 1 ≤ P.length :=
  ⟨_, inferInstance, star a, star_strong a, star_indepNum a ha,
    fun r p _ hp _ => star_leaves a r p hp, star_paths a⟩

/-- **Theorem 2 of Thomassé.** A strong digraph on at least two vertices, with stability number `α`,
has a connected spanning functional digraph with at most `α - 1` leaves.

Every vertex `v` has exactly one parent `q v`, joined to it by an arc of `D`, and `q v ≠ v`. The
functional digraph is connected because iterating `q` from any vertex reaches the same vertex `c`.
The leaves are the vertices that are not a parent. For `α = 1` there are no leaves, and the
functional digraph is a Hamiltonian circuit (Camion's theorem). -/
theorem functional_digraph {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hstrong : ∀ u v, ReflTransGen D.Adj u v) :
    ∃ q : V → V, (∀ v, D.Adj (q v) v ∧ q v ≠ v) ∧ (∃ c, ∀ v, ∃ n : ℕ, q^[n] v = c) ∧
      {v | ∀ w, q w ≠ v}.ncard ≤ D.toSimpleGraphInclusive.indepNum - 1 :=
  functional_digraph_proof D hstrong

/-- **Theorem of Las Vergnas (1976)**, Theorem 1 of Thomassé's article. Let `R` contain exactly one
vertex of each initial strong component of a finite digraph `D`, that is, of each strong component
that no arc enters. Then `D` has a spanning forest of arborescences with set of roots `R` and at
most `α` leaves.

The condition on `R` is stated through reachability: every vertex is reachable from `R`, and no
vertex of `R` is reachable from another one. A vertex `v` outside `R` has the parent `p v`, and
iterating `p` from any vertex reaches `R`. On `R` the value `p v = v` is a convention. -/
theorem las_vergnas_forest {V : Type*} [Fintype V] (D : Digraph V) (R : Finset V)
    (hdom : ∀ v, ∃ r ∈ R, ReflTransGen D.Adj r v)
    (hanti : ∀ r ∈ R, ∀ s ∈ R, ReflTransGen D.Adj r s → r = s) :
    ∃ p : V → V, (∀ v ∈ R, p v = v) ∧ (∀ v, v ∉ R → D.Adj (p v) v) ∧
      (∀ v, ∃ n : ℕ, p^[n] v ∈ R) ∧
      {v | ∀ w, w ∉ R → p w ≠ v}.ncard ≤ D.toSimpleGraphInclusive.indepNum :=
  las_vergnas_forest_proof D R hdom hanti

end Thomasse
