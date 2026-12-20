/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Yerko Montenegro. Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Symmetry

/-!
# Ádám's conjecture for oriented graphs

The construction replaces one side of Thomassen's bipartite graph $D_{20}$
by six independent twins per vertex. It gives a finite oriented graph where
every single arc reversal strictly increases the number of directed cycles.

C. Thomassen, “Ádám's conjecture”, J. Combin. Theory Ser. B 161 (2023),
[doi:10.1016/j.jctb.2023.01.005](https://doi.org/10.1016/j.jctb.2023.01.005).
-/

public section

namespace AdamConjecture

open Example

/-- There is a finite oriented graph with a directed cycle in which reversing any
one arc preserves or increases the number of directed cycles. -/
theorem adam_conjecture : ¬
    ∀ {V : Type} [Fintype V] (G : Digraph V),
      IsOriented G → 0 < numDirectedCycles G →
        ∃ u v, G.Adj u v ∧ numDirectedCycles (reverseArc G u v) < numDirectedCycles G := by
  intro h
  obtain ⟨u, v, ha, hlt⟩ := h graph oriented positive
  exact (all_reverse u v ha).not_gt hlt

end AdamConjecture
