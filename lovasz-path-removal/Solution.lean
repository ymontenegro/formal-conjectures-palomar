/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Yerko Montenegro. Licensed under the Apache License, Version 2.0.
See the LICENSE file at the root of this repository.
-/
module

public import LovaszPathRemoval.One

/-!
# Lovász's path removal conjecture for $k = 1$
-/

public section

open SimpleGraph

namespace LovaszPathRemoval

/-- Every pair of vertices in a finite $3$-connected graph is joined by an induced path
whose vertex deletion leaves a connected graph with at least two vertices. -/
theorem lovasz_path_removal.variants.one (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 3) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.induce {v | v ∉ P.support}) 1 := by
  exact exists_induced_path_isKConnected_one hG x y

end LovaszPathRemoval
