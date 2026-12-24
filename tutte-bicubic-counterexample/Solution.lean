/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TutteBicubic.Connectivity
public import TutteBicubic.NonHamiltonian

/-!
# A counterexample to Tutte's conjecture on bicubic graphs

The witness is the Ellingham–Horton graph on 54 vertices, `EllinghamHorton.G`.
-/

public section

/-- There is a counterexample with 54 vertices: a cubic graph, properly 2-colourable, connected after
the deletion of any set of fewer than three vertices, and not Hamiltonian. -/
theorem tutte_bicubic_conjecture_false :
    ∃ G : SimpleGraph (Fin 54), (∀ v, (G.neighborSet v).ncard = 3) ∧ G.Colorable 2 ∧
      (∀ S : Finset (Fin 54), S.card < 3 → (G.induce (↑S : Set (Fin 54))ᶜ).Connected) ∧
      ¬ G.IsHamiltonian :=
  ⟨EllinghamHorton.G, EllinghamHorton.cubic, EllinghamHorton.bipartite,
    EllinghamHorton.connected_of_card_lt_three, EllinghamHorton.not_isHamiltonian⟩

/-- **Tutte's conjecture on bicubic graphs is false**: not every finite 3-connected bipartite cubic
graph is Hamiltonian. -/
theorem tutte_bicubic_conjecture_general_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard = 3) → G.IsBipartite →
      (3 < Fintype.card V ∧
        ∀ S : Finset V, S.card < 3 → (G.induce (↑S : Set V)ᶜ).Connected) →
      G.IsHamiltonian := by
  obtain ⟨G, h1, h2, h3, h4⟩ := tutte_bicubic_conjecture_false
  exact fun H => h4 (H (Fin 54) G h1 h2 ⟨by simp, h3⟩)
