/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Yerko Montenegro. Licensed under the Apache License, Version 2.0.
See the LICENSE file at the root of this repository.
-/
module

public import LovaszPathRemoval.Two

/-!
# Lovász's path removal conjecture for k = 2

This proof adapts Section 3 of Chen, Gould and Yu,
[Graph connectivity after path removal](https://yu.math.gatech.edu/Papers/tightpath.pdf).
Theorem 8 states the version without the induced condition. Here both the
initial path and every competing detour are induced. We first maximize the
size of a robust core and then the sum of weights of vertices outside that
core and the path. A vertex in a component of size n has weight 2^n.
-/

public section

open SimpleGraph

namespace LovaszPathRemoval

/-- In a 5-connected graph any two vertices are joined by an induced path
whose deletion leaves a 2-connected graph. -/
theorem lovasz_path_removal.variants.two (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 5) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.induce {v | v ∉ P.support}) 2 := by
  exact exists_induced_path_isKConnected_two hG x y

end LovaszPathRemoval
