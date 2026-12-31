/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.FirstRoundStep

@[expose] public section

/-!
# The special moments of a family

The definitions of Section 4.5. The first special moment is the first moment at which the vertex is
tough, and the others may coincide with the time at which the previous stage ends.
-/

namespace CsokaLippner
section defs
variable {V : Type*} (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V)

/-- `{x} ∪ FX_k`, for given moments `m 0, m 1, …` (**Definition 4.20**). At step `k` the forbidden
edges are those that do not end in `B` at time `m k`. -/
def FX (x : V) (m : ℕ → ℕ) : ℕ → Set V
  | 0 => {x}
  | k+1 => grow G M {x} (FX x m k) k {e | e.2 ∉ BothSet G M S X (m k)}

/-- `n_0 = m_0` and `n_{k+1} = m_k + 2k`. -/
def stageStart (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => m 0
  | k+1 => m k + 2*k

variable [Fintype V]

/-- The number of edges that leave `Y` and do not end in `B` at time `j`. -/
noncomputable def leavingEdges (Y : Set V) (j : ℕ) : ℕ :=
  forbiddenEdges G Y {e | e.2 ∉ BothSet G M S X j}

/-- `m 0, …, m (i-1)` are the special moments of `x`: `m 0` is the first moment at which `x` is
tough and, for `1 ≤ k < i`, `m k` is the first moment from `n_k` on at which at most `d` of the
edges that leave `{x} ∪ FX_k` end outside `B`. -/
structure SpecialMoments (d : ℕ) (x : V) (m : ℕ → ℕ) (i : ℕ) : Prop where
  tough : IsTough G M S X (m 0) x
  tough_min : ∀ j < m 0, ¬ IsTough G M S X j x
  ge : ∀ k, 1 ≤ k → k < i → stageStart m k ≤ m k
  le : ∀ k, 1 ≤ k → k < i → leavingEdges G M S X (FX G M S X x m k) (m k) ≤ d
  min : ∀ k, 1 ≤ k → k < i → ∀ j, stageStart m k ≤ j → j < m k →
    d < leavingEdges G M S X (FX G M S X x m k) j

/-- The counter `c(n) = i`, that is, `n_i ≤ n < n_{i+1}`. -/
structure Counter (d : ℕ) (x : V) (n : ℕ) (m : ℕ → ℕ) (i : ℕ) : Prop where
  life : SpecialMoments G M S X d x m i
  one_le : 1 ≤ i
  le : stageStart m i ≤ n
  lt : ∀ j, stageStart m i ≤ j → leavingEdges G M S X (FX G M S X x m i) j ≤ d → n < j + 2*i

/-- **Definition 4.24**: the family of `x` is active at time `n` if `m_i ≤ n < n_{i+1}`. -/
def Active (d : ℕ) (x : V) (n : ℕ) : Prop :=
  ∃ m i, Counter G M S X d x n m i ∧
    ∃ j, stageStart m i ≤ j ∧ j ≤ n ∧ leavingEdges G M S X (FX G M S X x m i) j ≤ d
end defs

/-- `G` is a `c₀`-expander: at least `c₀ |A| (N - |A|) / N` edges leave each set `A`. -/
def IsExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (c₀ : ℝ) : Prop :=
  ∀ A : Set V, c₀ * A.ncard * (Fintype.card V - (A.ncard : ℝ)) / Fintype.card V ≤ ed G A Aᶜ

/-- The lower bound for the size of a family in Corollary 4.23. -/
noncomputable def familyBound (c₀ : ℝ) (d i : ℕ) : ℝ :=
  c₀^2 / (16 * d^2 * (d+1)^2) * (1 + c₀^3 / (128 * d^3 * (d+1)^3))^i

end CsokaLippner
