/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Group.Nat.Even

/-!
# The strong orientation theorem of Nash-Williams

Nash-Williams (1960) proved that the edges of every finite graph can be oriented so that, for every
ordered pair of vertices `x, y` at the same time, the connectivity from `x` to `y` in the
orientation is at least half the edge connectivity between `x` and `y` in the graph, rounded down.

A finite multigraph is given by finite types `V` of vertices and `E` of edges, and the two ends
`left e`, `right e` of each edge. Loops and parallel edges are allowed, and the graph need not be
connected. Connectivity is defined by cuts, as in the original paper.
-/

@[expose] public section

namespace NashWilliams

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A multigraph with vertices `V` and edges `E`. The edge `e` joins `left e` and `right e`. The
order of the two ends has no meaning by itself; it is used to describe orientations. -/
structure Graph (V E : Type*) where
  left : E → V
  right : E → V

/-- The edges with exactly one end in `S`. A loop is in no cut. -/
def cut (G : Graph V E) (S : Finset V) : Finset E :=
  univ.filter fun e => ¬ (G.left e ∈ S ↔ G.right e ∈ S)

/-- The edges that leave `S` in the orientation `o`, which directs `e` from `left e` to `right e` if
`o e = true`, and from `right e` to `left e` if `o e = false`. -/
def outCut (G : Graph V E) (o : E → Bool) (S : Finset V) : Finset E :=
  univ.filter fun e => if o e then G.left e ∈ S ∧ G.right e ∉ S
    else G.right e ∈ S ∧ G.left e ∉ S

/-- The edge connectivity between `x` and `y`: the minimum size of a cut that separates them. The
minimum is over a nonempty family if `x ≠ y`, since `{x}` separates them. For `x = y` the value is
`0` by convention. -/
noncomputable def localConnectivity (G : Graph V E) (x y : V) : ℕ :=
  if x = y then 0 else sInf {n | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ (cut G S).card = n}

/-- The arc connectivity from `x` to `y` in the orientation `o`: the minimum number of edges that
leave a set that contains `x` and not `y`. For `x = y` the value is `0` by convention. -/
noncomputable def directedConnectivity (G : Graph V E) (o : E → Bool) (x y : V) : ℕ :=
  if x = y then 0 else sInf {n | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ (outCut G o S).card = n}

/-- The orientation `o` keeps at least half of every local connectivity, rounded down. The division
is that of natural numbers. Nash-Williams calls these orientations admissible. -/
def WellBalanced (G : Graph V E) (o : E → Bool) : Prop :=
  ∀ x y, localConnectivity G x y / 2 ≤ directedConnectivity G o x y

/-- The degree of `v`. A loop counts twice. -/
def degree (G : Graph V E) (v : V) : ℕ :=
  (univ.filter fun e => G.left e = v).card + (univ.filter fun e => G.right e = v).card

/-- For an involution `p`, the number of pairs `{v, p v}` separated by `S`. -/
def pairCut (p : V → V) (S : Finset V) : ℕ := (S.filter fun v => p v ∉ S).card

/-- An odd-vertex-pairing: an involution `p` whose fixed points are the vertices of even degree. It
pairs each vertex `v` of odd degree with `p v`. -/
def IsOddPairing (G : Graph V E) (p : V → V) : Prop :=
  Function.Involutive p ∧ ∀ v, p v = v ↔ Even (degree G v)

/-- The cut of `S` has room for the pairs separated by `S` and for the local connectivity, rounded
down to an even number, of any two vertices separated by `S`. -/
def Feasible (G : Graph V E) (p : V → V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, 2 * (localConnectivity G x y / 2) + pairCut p S ≤ (cut G S).card

/-- An optimal odd-vertex-pairing, in the form of Corollary 3D of Nash-Williams: every set of
vertices is `Feasible`. -/
def IsOptimalPairing (G : Graph V E) (p : V → V) : Prop :=
  IsOddPairing G p ∧ ∀ S, Feasible G p S

/-- **The strong orientation theorem** (Nash-Williams 1960, Theorem 1). Every finite multigraph has
one orientation in which, for all `x` and `y`, the arc connectivity from `x` to `y` is at least half
the edge connectivity between `x` and `y`, rounded down. -/
theorem strong_orientation (G : Graph V E) : ∃ o : E → Bool, WellBalanced G o := by
  sorry

/-- **The odd-vertex-pairing theorem** (Nash-Williams 1960, Theorem 2). Every finite multigraph has
an optimal odd-vertex-pairing. -/
theorem exists_optimal_odd_pairing (G : Graph V E) : ∃ p : V → V, IsOptimalPairing G p := by
  sorry

/-- The global case, with one `k` for the whole graph: if every cut of a nonempty proper set of
vertices has at least `2 * k` edges, some orientation has at least `k` edges leaving every such
set. -/
theorem global_orientation (G : Graph V E) (k : ℕ)
    (h : ∀ S : Finset V, S.Nonempty → S ≠ univ → 2 * k ≤ (cut G S).card) :
    ∃ o : E → Bool, ∀ S : Finset V, S.Nonempty → S ≠ univ → k ≤ (outCut G o S).card := by
  sorry

end NashWilliams
