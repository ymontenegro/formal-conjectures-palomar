/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import StiebitzPartition.MinDegree
public import StiebitzPartition.Parts

/-!
# Decomposing graphs under degree constraints

The proofs are in `StiebitzPartition.Basic`, `StiebitzPartition.MinDegree` and
`StiebitzPartition.Parts`.
-/

public section

/-- **Stiebitz's theorem.** Let `G` be a finite nonempty graph and let `a`, `b` be functions from
the vertices to the natural numbers with `deg v ≥ a v + b v + 1` for every `v`. Then the vertices
split into two nonempty parts `A` and `Aᶜ` such that every `v ∈ A` has at least `a v` neighbours in
`A` and every `v ∈ Aᶜ` has at least `b v` neighbours in `Aᶜ`. -/
theorem stiebitz {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V → ℕ) (h : ∀ v, a v + b v + 1 ≤ G.degree v) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, a v ≤ (G.neighborFinset v ∩ A).card) ∧
      (∀ v ∈ Aᶜ, b v ≤ (G.neighborFinset v ∩ Aᶜ).card) :=
  Stiebitz.partition G a b h

/-- **Thomassen's conjecture**, proved by Stiebitz. A graph of minimum degree at least `s + t + 1`
has a partition of its vertices into two nonempty parts that induce subgraphs of minimum degree at
least `s` and at least `t`. -/
theorem stiebitz_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) (h : s + t + 1 ≤ G.minDegree) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      s ≤ (G.induce (A : Set V)).minDegree ∧
      t ≤ (G.induce ((Aᶜ : Finset V) : Set V)).minDegree :=
  Stiebitz.partition_minDegree G s t h

/-- **The bound is sharp.** For all `s` and `t`, the complete graph on `s + t + 1` vertices is
regular of degree `s + t`, one less than required, and has no partition as in `stiebitz` for the
constant functions `s` and `t`. -/
theorem stiebitz_sharp (s t : ℕ) :
    (∀ v, (⊤ : SimpleGraph (Fin (s + t + 1))).degree v = s + t) ∧
    ¬ ∃ A : Finset (Fin (s + t + 1)), A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, s ≤ ((⊤ : SimpleGraph (Fin (s + t + 1))).neighborFinset v ∩ A).card) ∧
      (∀ v ∈ Aᶜ, t ≤ ((⊤ : SimpleGraph (Fin (s + t + 1))).neighborFinset v ∩ Aᶜ).card) :=
  Stiebitz.sharp s t

/-- **Partitions into `k` parts.** If `deg v ≥ f₁ v + ⋯ + f_k v + (k - 1)` for every `v`, then the
vertices split into `k` nonempty parts such that every `v` in part `i` has at least `f_i v`
neighbours in it. The source assumes `k ≥ 2`. For `k = 1` the only part is the whole vertex set. The
hypothesis `1 ≤ k` makes the subtraction `k - 1` exact, and `k = 0` has to be excluded because a
nonempty set has no partition into zero parts. -/
theorem stiebitz_parts {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (f : Fin k → V → ℕ)
    (h : ∀ v, (∑ i, f i v) + (k - 1) ≤ G.degree v) :
    ∃ P : Fin k → Finset V, (∀ i, (P i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Finset.univ ∧
      ∀ i, ∀ v ∈ P i, f i v ≤ (G.neighborFinset v ∩ P i).card :=
  Stiebitz.partition_parts G hk f h
