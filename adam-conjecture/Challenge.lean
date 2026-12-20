/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Data.Set.Card

/-!
# Directed cycles and arc reversal

The definitions and challenge statement follow the Formal Conjectures file
`FormalConjectures/Other/AdamConjecture.lean` at revision
`f5a65bc408325c254b8ee959c5e960f460941bd8`.
-/

@[expose] public section

namespace AdamConjecture

variable {V : Type*}

/-- A digraph is an **oriented graph** if it has no loops and no pair of opposite arcs. -/
def IsOriented (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- The digraph obtained from `G` by reversing the arc `u → v`: the arc `u → v` is removed, the
arc `v → u` is added, and every other arc is unchanged. -/
def reverseArc (G : Digraph V) (u v : V) : Digraph V where
  Adj x y := (G.Adj x y ∧ ¬ (x = u ∧ y = v)) ∨ (x = v ∧ y = u)

/-- The number of directed cycles of `G`.

A directed cycle $v_1 \to v_2 \to \dots \to v_k \to v_1$ through $k \ge 2$ distinct vertices
corresponds to exactly one cyclic permutation $\sigma$ of `V` with $\sigma(v_i) = v_{i+1}$ and
support $\{v_1, \dots, v_k\}$. So we count the cyclic permutations that send every moved vertex
along an arc of `G`. -/
noncomputable def numDirectedCycles (G : Digraph V) : ℕ :=
  {σ : Equiv.Perm V | σ.IsCycle ∧ ∀ v, σ v ≠ v → G.Adj v (σ v)}.ncard

/-- There is a finite oriented graph with a directed cycle in which reversing any
one arc preserves or increases the number of directed cycles. -/
theorem adam_conjecture : ¬
    ∀ {V : Type} [Fintype V] (G : Digraph V),
      IsOriented G → 0 < numDirectedCycles G →
        ∃ u v, G.Adj u v ∧ numDirectedCycles (reverseArc G u v) < numDirectedCycles G := by
  sorry

end AdamConjecture
