/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Cycle
public import Mathlib.Logic.Relation

/-!
# Covering a strong digraph by circuits: Gallai's conjecture

T. Gallai asked in 1963 whether every strongly connected digraph `D` is covered by `α(D)` directed
circuits, where `α(D)` is the largest size of a stable set. S. Bessy and S. Thomassé proved it in
*Spanning a strong digraph by α circuits: A proof of Gallai's conjecture*, Combinatorica 27 (2007),
659–667, [doi:10.1007/s00493-007-2073-3](https://doi.org/10.1007/s00493-007-2073-3).

> **Conjecture 1.** Every strong digraph with stability `α` is spanned by the union of `α` circuits.

## How the statements are written

Only definitions from Mathlib are used.

* `D : Digraph V` has the arc `u → v` when `D.Adj u v`. The paper excludes loops. Here they are
  allowed, and they change neither the stable sets nor the circuits below.
* `D` is strong when `Relation.ReflTransGen D.Adj u v` holds for all `u` and `v`: there is a directed
  path, possibly of length zero, from `u` to `v`.
* A set is stable when no arc joins two distinct vertices of it. `D.toSimpleGraphInclusive` joins
  distinct vertices with an arc in at least one direction, and its `indepNum` is `α(D)`.
* A circuit is a `c : Cycle V`, a list of vertices up to rotation. `c.Nontrivial` says that it has at
  least two distinct vertices, `c.Nodup` that no vertex is repeated, and `c.Chain D.Adj` that each
  vertex has an arc to the next one, and the last to the first. Circuits of length two are allowed,
  as in the paper.
* `Nontrivial V` asks for at least two vertices. A single vertex has `α = 1` and no circuit of this
  kind.

"At most `α` circuits" is equivalent to "`α` circuits" when a circuit may be repeated.
-/

@[expose] public section

/-- **Gallai's conjecture, bound form.** Let `D` be a strongly connected finite digraph on at least
two vertices. If every stable set of `D` has at most `k` vertices, then the vertices of `D` are
covered by at most `k` directed circuits. The circuits may share vertices. -/
theorem gallai_circuit_cover {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v) (k : ℕ)
    (hk : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) → S.card ≤ k) :
    ∃ C : Finset (Cycle V), C.card ≤ k ∧
      (∀ c ∈ C, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj) ∧ ∀ v, ∃ c ∈ C, v ∈ c := by
  sorry

/-- **Gallai's conjecture** (Bessy and Thomassé, Corollary 1.1). The vertices of a strongly connected
finite digraph `D` on at least two vertices are covered by at most `α(D)` directed circuits, where
`α(D)` is the stability number of `D`, that is, the independence number of its underlying graph. -/
theorem gallai_alfa {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v) :
    ∃ C : Finset (Cycle V), C.card ≤ D.toSimpleGraphInclusive.indepNum ∧
      (∀ c ∈ C, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj) ∧ ∀ v, ∃ c ∈ C, v ∈ c := by
  sorry

/-- **Camion's theorem**, the case `α(D) = 1`. A strongly connected finite digraph on at least two
vertices in which any two distinct vertices are joined by an arc, in at least one direction, has a
Hamiltonian circuit. Strong tournaments are the case of exactly one arc for each pair. -/
theorem camion {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v)
    (hT : ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u) :
    ∃ c : Cycle V, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj ∧ ∀ v, v ∈ c := by
  sorry
