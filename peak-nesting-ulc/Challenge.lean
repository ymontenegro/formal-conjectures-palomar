/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Ultra log-concavity fails for peak-nesting polynomials

P. Alexandersson and L. S. Maia Leite, *Peaks and peak-nestings on unit interval graphs*,
[arXiv:2609.38084v1](https://arxiv.org/abs/2609.38084v1), attach to every unit interval graph its
*peak-nesting*, the largest number of peak-cliques with a common vertex. The polynomials
`Pnest_n(t)` and `Pnest^c_n(t)` record its distribution over all, respectively all connected, unit
interval graphs `Γ_a` given by area sequences `a` of size `n`.

> **Conjecture 3.14.** The coefficients of `Pnest_n(t)` and `Pnest^c_n(t)` form ultra log-concave
> sequences for all `n ∈ ℕ`.

The theorems below state that this is false, and that each family fails on its own, at `n = 130`
and at `n = 139`. The failure was reported earlier by others; see `formalization.yaml`.

The definitions follow Sections 2.1, 3 and 3.1 of the paper. Vertices are
`Fin n = {0, …, n - 1}` instead of `[n] = {1, …, n}`, so the entry `a_i` of the paper is the value
of `a` at `i - 1`.
-/

@[expose] public section

open Polynomial

namespace UIG

/-! ### Section 2.1: sequences -/

/-- `b_0, …, b_d` is log-concave: `b_i ^ 2 ≥ b_{i+1} b_{i-1}` for `i = 1, …, d-1`. -/
def LogConcave (d : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ d - 1 → b i ^ 2 ≥ b (i + 1) * b (i - 1)

/-- `b_0, …, b_d` is ultra log-concave: `b_i / binom(d, i)` is log-concave. The indices used by
`LogConcave d` lie in `0, …, d`, where the binomial coefficients are positive. -/
def UltraLogConcave (d : ℕ) (b : ℕ → ℝ) : Prop :=
  LogConcave d fun i => b i / (d.choose i : ℝ)

/-! ### Section 3: area sequences, unit interval graphs, peak-nesting -/

/-- `DP(n)`: area sequences of size `n`, i.e. `a_i < i` for `1 ≤ i ≤ n` and `a_i ≤ a_{i-1} + 1`
for `2 ≤ i ≤ n`. In particular `a_1 = 0`. With vertices numbered from `0`, the first condition
reads `a i ≤ i`. -/
def DP (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => Finset.range (i + 1)).filter fun a =>
    ∀ i j : Fin n, (j : ℕ) = i + 1 → a j ≤ a i + 1

/-- The unit interval graph `Γ_a` of an area sequence `a`: for `j < i`, the pair `{j, i}` is an
edge iff `i - a_i ≤ j`. For `a ∈ DP n` we have `a_i ≤ i` in the present numbering, so the natural
number subtraction is never truncated. -/
def Γ {n : ℕ} (a : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u < v ∧ (v : ℕ) - a v ≤ u) ∨ (v < u ∧ (u : ℕ) - a u ≤ v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact absurd h.1 (lt_irrefl _)⟩

/-- Peak-edges: an isolated vertex `i` (`i = j`), or an edge `ij`, `i < j`, such that neither
`{i, j+1}` nor `{i-1, j}` is an edge. -/
def IsPeakEdge {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : Prop :=
  (i = j ∧ ∀ v, ¬ G.Adj i v) ∨
  (i < j ∧ G.Adj i j ∧ (∀ j' : Fin n, (j' : ℕ) = j + 1 → ¬ G.Adj i j') ∧
    ∀ i' : Fin n, (i' : ℕ) + 1 = i → ¬ G.Adj i' j)

open Classical in
/-- The set of peak-cliques `{i, i+1, …, j}`, for `ij` a peak-edge. -/
noncomputable def peakCliques {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter fun p : Fin n × Fin n => IsPeakEdge G p.1 p.2).image
    fun p => Finset.Icc p.1 p.2

/-- Peak-nesting of a vertex: the number of peak-cliques containing it. -/
noncomputable def pnestVertex {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ((peakCliques G).filter fun C => v ∈ C).card

/-- Peak-nesting of a graph: the maximum over all vertices. -/
noncomputable def pnest {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (pnestVertex G)

/-! ### Section 3.1: the polynomials and the conjecture -/

/-- The peak-nesting polynomial `Pnest_n(t)`: the sum of `t ^ pnest(Γ_a)` over all area sequences
`a` of size `n`, with `Pnest_0(t) = 1`. -/
noncomputable def Pnest (n : ℕ) : ℕ[X] :=
  if n = 0 then 1 else ∑ a ∈ DP n, X ^ pnest (Γ a)

open Classical in
/-- `Pnest^c_n(t)`: the sum over connected graphs, with `Pnest^c_0(t) = 0`. -/
noncomputable def PnestC (n : ℕ) : ℕ[X] :=
  if n = 0 then 0 else ∑ a ∈ (DP n).filter (fun a => (Γ a).Connected), X ^ pnest (Γ a)

/-- The coefficients `b_0, …, b_d` of a polynomial of degree `d` are ultra log-concave. -/
def CoeffsULC (p : ℕ[X]) : Prop :=
  UltraLogConcave p.natDegree fun i => (p.coeff i : ℝ)

/-- **Conjecture 3.14.** The coefficients of `Pnest_n(t)` and `Pnest^c_n(t)` form ultra
log-concave sequences for all `n ∈ ℕ`. In the paper `ℕ = {1, 2, 3, …}`. -/
def Conjecture_3_14 : Prop :=
  ∀ n : ℕ, 1 ≤ n → CoeffsULC (Pnest n) ∧ CoeffsULC (PnestC n)

/-- The coefficients of `Pnest_130(t)` are not ultra log-concave. -/
theorem not_ulc_Pnest_130 : ¬ CoeffsULC (Pnest 130) := by
  sorry

/-- The coefficients of `Pnest^c_139(t)` are not ultra log-concave. -/
theorem not_ulc_PnestC_139 : ¬ CoeffsULC (PnestC 139) := by
  sorry

/-- **Conjecture 3.14 of arXiv:2609.38084v1 is false.** -/
theorem not_conjecture_3_14 : ¬ Conjecture_3_14 := by
  sorry

end UIG
