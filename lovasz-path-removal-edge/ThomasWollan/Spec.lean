/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Definitions for Thomas–Wollan, *An improved linear edge bound for graph linkages*

R. Thomas, P. Wollan, European J. Combin. 26 (2005) 309–324.

* `IsLinkedSet G X` — the pair `(G, X)` is *linked* (paper, §1): for every `l` and distinct vertices
  `s₁, …, s_l, t₁, …, t_l` of `X` there are pairwise vertex-disjoint paths `Pᵢ` from `sᵢ` to `tᵢ`
  with no internal vertex in `X`.
* `IsKLinked G k` — `G` is *`k`-linked* (paper, §1): `G` has at least `2k` vertices and for every
  sequence `s₁, …, s_k, t₁, …, t_k` of distinct vertices there are pairwise vertex-disjoint paths
  `Pᵢ` from `sᵢ` to `tᵢ`.
* `IsLinkedPairs G ℓ` — the variant used by Delcourt–Postle (Definitions 5.4–5.5 there): any `ℓ`
  pairs `(sᵢ, tᵢ)` with the `sᵢ` distinct, the `tᵢ` distinct and `sᵢ = tⱼ` only if `i = j` are
  joined by pairwise vertex-disjoint paths (so `sᵢ = tᵢ` is allowed).
* `rho G Y` — `ρ(Y)`, the number of edges of `G` with at least one end in `Y`.
* `IsMassed G X λ` — `(G, X)` is *`λ`-massed* (paper, §1), for a natural number `λ`:
  (1) `ρ(V − X) > λ |V − X|`, and (2) every separation `(A, B)` of `G` with `X ⊆ A` and
  `|A ∩ B| ≤ |X| − 1` satisfies `ρ(B − A) ≤ λ |B − A|`.
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*}

/-- The pair `(G, X)` is linked: for all `l` and all distinct `s₁, …, s_l, t₁, …, t_l ∈ X` there are
pairwise vertex-disjoint paths `pᵢ` from `sᵢ` to `tᵢ` such that no internal vertex of any `pᵢ`
belongs to `X`. -/
def IsLinkedSet (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ (l : ℕ) (s t : Fin l → V), (∀ i, s i ∈ X) → (∀ i, t i ∈ X) →
    Function.Injective s → Function.Injective t → (∀ i j, s i ≠ t j) →
    ∃ p : ∀ i, G.Walk (s i) (t i), (∀ i, (p i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support) ∧
      ∀ i, ∀ x ∈ (p i).support, x ∈ X → x = s i ∨ x = t i

/-- `G` is `k`-linked (Thomas–Wollan): it has at least `2k` vertices, and for every sequence
`s₁, …, s_k, t₁, …, t_k` of distinct vertices there are pairwise vertex-disjoint paths `pᵢ` from
`sᵢ` to `tᵢ`. -/
def IsKLinked [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  2 * k ≤ Fintype.card V ∧
  ∀ s t : Fin k → V, Function.Injective s → Function.Injective t → (∀ i j, s i ≠ t j) →
    ∃ p : ∀ i, G.Walk (s i) (t i), (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support

/-- `G` is `ℓ`-linked in the sense of Delcourt–Postle: for any `ℓ` pairs `(sᵢ, tᵢ)` with the `sᵢ`
distinct, the `tᵢ` distinct and `sᵢ = tⱼ` only if `i = j`, there are pairwise vertex-disjoint
paths from `sᵢ` to `tᵢ`. -/
def IsLinkedPairs (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∀ s t : Fin ℓ → V, Function.Injective s → Function.Injective t →
    (∀ i j, s i = t j → i = j) →
    ∃ p : ∀ i, G.Walk (s i) (t i), (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support

open Classical in
/-- `ρ(Y)`: the number of edges of `G` with at least one end in `Y`. -/
noncomputable def rho [Fintype V] (G : SimpleGraph V) (Y : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ∃ y ∈ Y, y ∈ e).card

/-- `(G, X)` is `λ`-massed: (1) `ρ(V − X) > λ |V − X|`, and (2) every separation `(A, B)` of `G`
(`A ∪ B = V` and every edge has both ends in `A` or both ends in `B`) with `X ⊆ A` and
`|A ∩ B| < |X|` satisfies `ρ(B − A) ≤ λ |B − A|`. -/
def IsMassed [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (lam : ℕ) : Prop :=
  lam * (univ \ X).card < rho G (univ \ X) ∧
  ∀ A B : Finset V, A ∪ B = univ →
    (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
    X ⊆ A → (A ∩ B).card < X.card → rho G (B \ A) ≤ lam * (B \ A).card

end ThomasWollan
