/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Card

/-!
# Not every 2-tough graph is Hamiltonian

D. Bauer, H. J. Broersma and H. J. Veldman, *Not every 2-tough graph is Hamiltonian*, Discrete
Applied Mathematics 99 (2000), 317–321,
[doi:10.1016/S0166-218X(99)00141-9](https://doi.org/10.1016/S0166-218X(99)00141-9), refuted the
conjecture that every 2-tough graph is Hamiltonian, usually attributed to Chvátal.

> **Corollary 5.** For every `ε > 0` there exists a `(9/4 - ε)`-tough nontraceable graph.

A graph is *traceable* if it has a Hamilton path. The paper takes `m` disjoint copies of a graph
`L` on 8 vertices with two distinguished vertices `u` and `v`, adds all edges between the `2m`
copies of `u` and `v`, and joins the result to a complete graph `T = K_ℓ`. The theorems below give
the toughness of this graph `G(L, u, v, ℓ, m)`, the conditions on `ℓ` and `m` that exclude Hamilton
paths and cycles, the example on 42 vertices, and Corollary 5.

Hamilton paths and cycles are those of Mathlib: `SimpleGraph.Walk.IsHamiltonian` and
`SimpleGraph.IsHamiltonian`. Mathlib counts the graph on one vertex as Hamiltonian. Corollary 5
therefore records that the graph has at least three vertices.
-/

@[expose] public section

namespace Toughness

/-! ### Toughness -/

/-- `G` is `t`-tough: `|S| ≥ t · c(G - S)` for every set `S` of vertices whose deletion leaves
`c(G - S) > 1` connected components. -/
def IsTough {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Finset V, 1 < Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent →
    t * Nat.card (G.induce (↑S : Set V)ᶜ).ConnectedComponent ≤ S.card

/-! ### The construction -/

/-- Adjacency in the graph `L` of Fig. 1: the 4-cycle `4567` and, on each of its sides, one vertex
of degree 2 joined to both ends of the side. These four vertices are `0` (on `47`), `1` (on `45`),
`2` (on `56`) and `3` (on `67`). -/
def adjL : Fin 8 → Fin 8 → Bool
  | 0, 4 | 4, 0 | 0, 7 | 7, 0 | 1, 4 | 4, 1 | 1, 5 | 5, 1
  | 2, 5 | 5, 2 | 2, 6 | 6, 2 | 3, 6 | 6, 3 | 3, 7 | 7, 3
  | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 7 | 7, 6 | 4, 7 | 7, 4 => true
  | _, _ => false

/-- The two distinguished vertices of `L`: `u = 0` and `v = 2`, on opposite sides. -/
def term (x : Fin 8) : Bool := x == 0 || x == 2

/-- Vertices of `G(L, u, v, ℓ, m)`: the `ℓ` vertices of `T = K_ℓ`, and `m` copies of `L`. -/
abbrev Vert (l m : ℕ) : Type := Fin l ⊕ Fin m × Fin 8

/-- Adjacency in `G(L, u, v, ℓ, m)`. Vertices of `T` are adjacent to all other vertices. Two
vertices in copies of `L` are adjacent if they are adjacent in the same copy, or if they are
distinct and each of them is the vertex `u` or `v` of its copy. -/
def adjG {l m : ℕ} : Vert l m → Vert l m → Prop
  | .inl a, .inl b => a ≠ b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr p, .inr q =>
    (p.1 = q.1 ∧ adjL p.2 q.2 = true) ∨ (p ≠ q ∧ term p.2 = true ∧ term q.2 = true)

/-- The graph `G(L, u, v, ℓ, m)` of Bauer, Broersma and Veldman. -/
def bbv (l m : ℕ) : SimpleGraph (Vert l m) where
  Adj := adjG
  symm := ⟨by
    have hL : ∀ x y, adjL x y = true → adjL y x = true := by decide
    rintro (a | p) (b | q) h
    · exact fun e => h e.symm
    · trivial
    · trivial
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1.symm, hL _ _ h2⟩
      · exact .inr ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨by
    have hL : ∀ x, adjL x x ≠ true := by decide
    rintro (a | p) h
    · exact h rfl
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hL _ h2
      · exact h1 rfl⟩

/-! ### Results -/

/-- **Theorem 3 for `H = L`.** If `m ≥ 2ℓ + 3`, then `G(L, u, v, ℓ, m)` has no Hamilton path. -/
theorem bbv_nontraceable {l m : ℕ} (h : 2 * l + 3 ≤ m) :
    ¬ ∃ (a b : Vert l m) (p : (bbv l m).Walk a b), p.IsHamiltonian := by
  sorry

/-- **Remark 1 for `H = L`.** If `ℓ ≥ 1` and `m ≥ 2ℓ + 1`, then `G(L, u, v, ℓ, m)` has no Hamilton
cycle. -/
theorem bbv_nonhamiltonian {l m : ℕ} (hl : 1 ≤ l) (h : 2 * l + 1 ≤ m) :
    ¬ (bbv l m).IsHamiltonian := by
  sorry

/-- **Theorem 4.** For `ℓ ≥ 2` and `m ≥ 1`, the toughness of `G(L, u, v, ℓ, m)` is
`(ℓ + 4m) / (2m + 1)`: this is the largest `t` for which the graph is `t`-tough. -/
theorem bbv_tough_iff {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (t : ℝ) :
    IsTough (bbv l m) t ↔ t ≤ (l + 4 * m) / (2 * m + 1) := by
  sorry

/-- **Remark 1.** `G(L, u, v, 2, 5)` has 42 vertices, is 2-tough and is not Hamiltonian. This
refutes the conjecture that every 2-tough graph is Hamiltonian. -/
theorem bbv_two_five : Fintype.card (Vert 2 5) = 42 ∧ IsTough (bbv 2 5) 2 ∧
    ¬ (bbv 2 5).IsHamiltonian := by
  sorry

/-- **Corollary 5.** For every `ε > 0` there is a `(9/4 - ε)`-tough graph without a Hamilton
path. -/
theorem exists_tough_nontraceable (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      3 ≤ Fintype.card V ∧ IsTough G (9 / 4 - ε) ∧
        ¬ ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  sorry

end Toughness
