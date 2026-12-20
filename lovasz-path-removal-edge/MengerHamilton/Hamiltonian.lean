/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MengerHamilton.Menger

/-!
# Vertex connectivity

Extracted from Juan Pablo Traverso Gianini's
[Hamiltonian.lean](https://github.com/jtraverso/menger-hamiltonian/blob/35c5f684f9bfbd244bd0999ce725623ab571adb6/MengerHamilton/Hamiltonian.lean).
This version omits the imports of ClosureAux and ChvatalErdosAux and the theorems
about Hamiltonian cycles. The definition and its namespace are unchanged.
-/

@[expose] public section

open SimpleGraph

namespace Hamiltonicity

variable {V : Type*}

/-- `G` is `k`-connected: it has more than `k` vertices and stays connected after the deletion of
any set of fewer than `k` vertices. -/
def IsKConnected [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Set V, S.ncard < k → (G.induce Sᶜ).Connected

end Hamiltonicity
