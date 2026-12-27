/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.Induction
public import NashWilliams.Augmentation

/-!
# The strong orientation theorem of Nash-Williams

The statements of `Challenge.lean`, with proofs from the library `NashWilliams`.
-/

public section

namespace NashWilliams

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- **The odd-vertex-pairing theorem** (Nash-Williams 1960, Theorem 2). Every finite multigraph has
an optimal odd-vertex-pairing. -/
theorem exists_optimal_odd_pairing (G : Graph V E) : ∃ p : V → V, IsOptimalPairing G p :=
  smallerOptimal _ V E G (Nat.lt_succ_self _)

/-- **The strong orientation theorem** (Nash-Williams 1960, Theorem 1). Every finite multigraph has
one orientation in which, for all `x` and `y`, the arc connectivity from `x` to `y` is at least half
the edge connectivity between `x` and `y`, rounded down. -/
theorem strong_orientation (G : Graph V E) : ∃ o : E → Bool, WellBalanced G o := by
  obtain ⟨p, hp⟩ := exists_optimal_odd_pairing G
  exact exists_wellBalanced_of_optimalPairing G hp

/-- The global case, with one `k` for the whole graph: if every cut of a nonempty proper set of
vertices has at least `2 * k` edges, some orientation has at least `k` edges leaving every such
set. -/
theorem global_orientation (G : Graph V E) (k : ℕ)
    (h : ∀ S : Finset V, S.Nonempty → S ≠ univ → 2 * k ≤ (cut G S).card) :
    ∃ o : E → Bool, ∀ S : Finset V, S.Nonempty → S ≠ univ → k ≤ (outCut G o S).card := by
  obtain ⟨o, ho⟩ := strong_orientation G
  refine ⟨o, fun S hS hSu => ?_⟩
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra hall
    exact hSu (eq_univ_iff_forall.mpr fun y => by_contra fun hy => hall ⟨y, hy⟩)
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  have h1 : 2 * k ≤ localConnectivity G x y :=
    le_localConnectivity G hxy fun T hT hT' =>
      h T ⟨x, hT⟩ (by rintro rfl; exact hT' (mem_univ y))
  have h2 : directedConnectivity G o x y ≤ (outCut G o S).card := by
    simp only [directedConnectivity, hxy, ite_false]
    exact csInf_le' ⟨S, hx, hy, rfl⟩
  have h3 := ho x y
  omega

end NashWilliams
