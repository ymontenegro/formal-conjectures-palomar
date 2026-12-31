/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Definitions of the statement

The same definitions as in `Challenge.lean`.
-/

namespace CsokaLippner

noncomputable section
open scoped Classical

/-- The number of edges between `A` and its complement. -/
def boundary {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  ((A ×ˢ Aᶜ).filter fun e => G.Adj e.1 e.2).card

/-- `v` is a free vertex: no edge of `M` contains it. -/
def free {n : ℕ} (M : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ w, ¬ M.Adj v w

/-- `M` is a matching of `G`, given as a graph with the same vertices. -/
def matching {n : ℕ} (G M : SimpleGraph (Fin n)) : Prop :=
  M ≤ G ∧ ∀ v x y, M.Adj v x → M.Adj v y → x = y

/-- `p` is an augmenting path of length `ℓ`: a path of `G` without repeated vertices that joins two
free vertices and whose edges are alternately outside `M` and in `M`. -/
def augments {n ℓ : ℕ} (G M : SimpleGraph (Fin n)) (p : Fin (ℓ + 1) → Fin n) : Prop :=
  0 < ℓ ∧ Odd ℓ ∧ Function.Injective p ∧ free M (p 0) ∧ free M (p (Fin.last ℓ)) ∧
    ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ) ∧
      (M.Adj (p i.castSucc) (p i.succ) ↔ i.val % 2 = 1)

end
end CsokaLippner
