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

public import EdgeRanks.Finish

/-!
# Lovász path removal by deleting edges

This adapts the proof of [Kawarabayashi, Lee, Reed and Wollan, Theorem 1.3](https://doi.org/10.1016/j.jctb.2007.11.003).
The construction uses a truncated boundary weight for both cores. To route
repeated terminals, it reserves all of them and applies the Thomas–Wollan
theorem to distinct neighbors in the remaining graph. The resulting bound is
7776 k⁴ + k + 2. Menger and Thomas–Wollan are from Juan Pablo Traverso
Gianini. See the license and source information in each library.
-/

public section

open SimpleGraph

namespace LovaszPathRemoval

/-- In a sufficiently connected graph, any two vertices are joined by an induced
path whose edge deletion leaves a k-connected graph. -/
theorem lovasz_path_removal.variants.edge_removal :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, ∃ P : G.Walk x y,
        P.IsPath ∧ P.toSubgraph.IsInduced ∧ IsKConnected (G.deleteEdges P.edgeSet) k := by
  exact ⟨Edge.threshold, fun _ _ _ _ hg x y => Edge.edge_path hg x y⟩

end LovaszPathRemoval
