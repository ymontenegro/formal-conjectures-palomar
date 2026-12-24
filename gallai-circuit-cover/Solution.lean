/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GallaiCircuits.Main

/-!
# Covering a strong digraph by circuits: Gallai's conjecture

The proofs are in `GallaiCircuits.Main`. They use integer weights on the arcs and a circulation of
minimum weight in place of the cyclic orders of Bessy and Thomassé; see `README.md`.
-/

public section

/-- **Gallai's conjecture, bound form.** Let `D` be a strongly connected finite digraph on at least
two vertices. If every stable set of `D` has at most `k` vertices, then the vertices of `D` are
covered by at most `k` directed circuits. The circuits may share vertices. -/
theorem gallai_circuit_cover {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v) (k : ℕ)
    (hk : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) → S.card ≤ k) :
    ∃ C : Finset (Cycle V), C.card ≤ k ∧
      (∀ c ∈ C, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj) ∧ ∀ v, ∃ c ∈ C, v ∈ c :=
  Gallai.gallai_circuit_cover D hD k hk

/-- **Gallai's conjecture** (Bessy and Thomassé, Corollary 1.1). The vertices of a strongly connected
finite digraph `D` on at least two vertices are covered by at most `α(D)` directed circuits, where
`α(D)` is the stability number of `D`, that is, the independence number of its underlying graph. -/
theorem gallai_alfa {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v) :
    ∃ C : Finset (Cycle V), C.card ≤ D.toSimpleGraphInclusive.indepNum ∧
      (∀ c ∈ C, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj) ∧ ∀ v, ∃ c ∈ C, v ∈ c :=
  Gallai.gallai_alfa D hD

/-- **Camion's theorem**, the case `α(D) = 1`. A strongly connected finite digraph on at least two
vertices in which any two distinct vertices are joined by an arc, in at least one direction, has a
Hamiltonian circuit. Strong tournaments are the case of exactly one arc for each pair. -/
theorem camion {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v)
    (hT : ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u) :
    ∃ c : Cycle V, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj ∧ ∀ v, v ∈ c :=
  Gallai.camion D hD hT
