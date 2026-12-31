/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# Short augmenting paths in expanders

Reference: E. Csóka and G. Lippner, *Invariant random perfect matchings in Cayley graphs*, Groups
Geom. Dyn. 11 (2017), 211–243, arXiv:1211.2374, Theorem 1.4.

In a regular expander, a matching that leaves a proportion `ε` of the vertices free has an
augmenting path of length `O(log³ (2 / ε))`, unless few edges leave some set of odd size.

## Conventions

* Graphs are finite and simple, with vertices in `Fin n`. A matching is a subgraph `M` in which
  every vertex has at most one neighbour.
* The number `n` of vertices is even. The article does not say this in Theorem 1.4, and without it
  the statement fails: take the complete graph on five vertices and a matching with two edges.
* Expansion is the condition of Section 1.1 of the article, `|E(A, Aᶜ)| ≥ c₀ |A| |Aᶜ|`, where sizes
  are divided by `n`.
* The bound has `log (2 / ε)` instead of `log (1 / ε)`, so that it is positive for `ε = 1`.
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

/-- **Csóka–Lippner, Theorem 1.4, for graphs of even order.** For every `c₀ > 0` and every integer
`d ≥ 3` there is a constant `C > 0` with the following property. Let `G` be a `d`-regular graph on
an even number `n` of vertices such that at least `c₀ |A| (n - |A|) / n` edges leave every set `A`
of vertices. If a matching `M` leaves at least `ε n` vertices free, with `0 < ε ≤ 1`, then there is
an augmenting path of length at most `C log³ (2 / ε)`, or there is a set `A` of odd size, with
`3 ≤ |A| < n - 1`, that at most `d` edges leave. -/
theorem short_augmenting_path :
    ∀ c₀ : ℝ, 0 < c₀ → ∀ d : ℕ, 3 ≤ d →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → Even n →
    ∀ G M : SimpleGraph (Fin n),
    (∀ v, (Finset.univ.filter fun w => G.Adj v w).card = d) →
    (∀ A : Finset (Fin n), c₀ * A.card * (n - (A.card : ℝ)) / n ≤ boundary G A) →
    matching G M → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ε * n ≤ (Finset.univ.filter (free M)).card →
    (∃ ℓ : ℕ, (ℓ : ℝ) ≤ C * (Real.log (2 / ε)) ^ 3 ∧
      ∃ p : Fin (ℓ + 1) → Fin n, augments G M p) ∨
    (∃ A : Finset (Fin n), 3 ≤ A.card ∧ A.card + 1 < n ∧ Odd A.card ∧ boundary G A ≤ d) :=
  sorry

end
end CsokaLippner
