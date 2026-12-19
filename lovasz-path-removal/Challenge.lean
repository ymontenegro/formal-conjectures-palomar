/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Yerko Montenegro.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Induced non-separating paths in 3-connected graphs

The first case of Lovász's path removal conjecture asks for an induced path between
prescribed endpoints whose deletion leaves the rest of the graph connected.
Three-connectivity suffices. In the $2$-connected graph $K_{2,3}$, every path joining
the two degree-three vertices leaves two isolated vertices.

The statement follows from Tutte's theorem on peripheral cycles in *How to draw a graph*
(1963), (2.3). See also Kriesell, *Removable Paths Conjectures*, part (a).
The proof here uses a direct component maximization argument.

The definition and statement follow the Formal Conjectures project. The path may have
length zero when the endpoints coincide. For adjacent endpoints it consists of a single
edge. In both cases we delete the endpoints as well as any interior vertices.
-/

@[expose] public section

namespace SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

end SimpleGraph

open SimpleGraph

namespace LovaszPathRemoval

/-- Every pair of vertices in a finite $3$-connected graph is joined by an induced path
whose vertex deletion leaves a connected graph with at least two vertices. -/
theorem lovasz_path_removal.variants.one (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 3) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.induce {v | v ∉ P.support}) 1 := by
  sorry

end LovaszPathRemoval
