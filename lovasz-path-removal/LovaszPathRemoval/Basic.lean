/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Vertex connectivity

The definition `SimpleGraph.IsKConnected` of
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean` in
google-deepmind/formal-conjectures, copied verbatim.
-/

@[expose] public section

namespace SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

end SimpleGraph
