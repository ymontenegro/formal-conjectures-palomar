/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# A counterexample to Tutte's conjecture on bicubic graphs

In 1971 Tutte wrote that it is tempting to conjecture that every 3-connected bipartite cubic graph is
Hamiltonian. J. D. Horton gave the first counterexample, with 96 vertices, in 1976. M. N. Ellingham and
J. D. Horton, *Non-hamiltonian 3-connected cubic bipartite graphs*, J. Combin. Theory Ser. B 34 (1983),
350–353, gave one with 54 vertices. Both facts are cited through G. Brinkmann, J. Goedgebeur and
B. D. McKay, *The minimality of the Georges–Kelmans graph*,
[arXiv:2101.00943](https://arxiv.org/abs/2101.00943), who prove that the smallest counterexample has
50 vertices.

The statements use only notions from Mathlib. All graphs are finite and simple.

* Cubic: every vertex has exactly three neighbours.
* 3-connected: the graph has more than three vertices, and deleting any set of fewer than three
  vertices leaves a connected graph. In Mathlib a connected graph is nonempty.
* Hamiltonian: Mathlib's `SimpleGraph.IsHamiltonian`, a cycle through every vertex. Mathlib also calls
  the graph with one vertex Hamiltonian; cubic graphs have more vertices.
-/

public section

/-- **Tutte's conjecture on bicubic graphs is false**: not every finite 3-connected bipartite cubic
graph is Hamiltonian. -/
theorem tutte_bicubic_conjecture_general_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard = 3) → G.IsBipartite →
      (3 < Fintype.card V ∧
        ∀ S : Finset V, S.card < 3 → (G.induce (↑S : Set V)ᶜ).Connected) →
      G.IsHamiltonian := by
  sorry

/-- There is a counterexample with 54 vertices: a cubic graph, properly 2-colourable, connected after
the deletion of any set of fewer than three vertices, and not Hamiltonian. -/
theorem tutte_bicubic_conjecture_false :
    ∃ G : SimpleGraph (Fin 54), (∀ v, (G.neighborSet v).ncard = 3) ∧ G.Colorable 2 ∧
      (∀ S : Finset (Fin 54), S.card < 3 → (G.induce (↑S : Set (Fin 54))ᶜ).Connected) ∧
      ¬ G.IsHamiltonian := by
  sorry
