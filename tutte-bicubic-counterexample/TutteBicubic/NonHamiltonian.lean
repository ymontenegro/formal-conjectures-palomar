/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TutteBicubic.Certificate

/-! # The Ellingham–Horton graph is not Hamiltonian

A Hamiltonian cycle uses exactly two of the three edges at each vertex and crosses the boundary of every
proper nonempty vertex set. The certificate shows that these conditions are contradictory. -/

@[expose] public section

namespace EllinghamHorton

open SimpleGraph

theorem checkBase_cert : checkBase clauses origins 0 = true := by decide +kernel

theorem checkLemmas_cert : checkLemmas clauses steps origins.length = true := by decide +kernel

theorem last_clause : clause clauses (origins.length + steps.length - 1) = 0 ∧ 0 < steps.length := by
  decide +kernel

/-- The vertex with number `n`, reduced modulo 54. -/
def vertex (n : Nat) : Fin 54 := Fin.ofNat 54 n

theorem vertex_val (v : Fin 54) : vertex v.1 = v := by
  apply Fin.ext
  simp [vertex]

section
variable {a : Fin 54} (p : G.Walk a a)

/-- Edge `i` lies on the cycle `p`. -/
def InCycle (i : Nat) : Prop := s(vertex (edge i).1, vertex (edge i).2) ∈ p.edges

variable {p}

theorem inCycle_iff {u : Fin 54} {q : Nat × Nat} (hq : q ∈ nbrs u.1) :
    InCycle p q.2 ↔ s(u, vertex q.1) ∈ p.edges := by
  obtain ⟨-, -, h | h⟩ := nbrs_spec u.1 u.2 q hq
  · simp only [InCycle, h, vertex_val]
  · simp only [InCycle, h, vertex_val]
    rw [Sym2.eq_swap]

theorem litTrue_even (x : Nat → Prop) (i : Nat) : LitTrue x (2 * i) ↔ x i := by
  simp [LitTrue]

theorem litTrue_odd (x : Nat → Prop) (i : Nat) : LitTrue x (2 * i + 1) ↔ ¬ x i := by
  have h : (2 * i + 1) / 2 = i := by omega
  simp [LitTrue, h]

theorem holds_bit {x : Nat → Prop} {l : Nat} (h : LitTrue x l) : Holds x (2 ^ l) :=
  ⟨l, by simp, h⟩

theorem holds_or_left {x : Nat → Prop} {C D : Nat} (h : Holds x C) : Holds x (C ||| D) := by
  obtain ⟨l, hl, hx⟩ := h
  exact ⟨l, by simp [Nat.testBit_or, hl], hx⟩

theorem holds_or_right {x : Nat → Prop} {C D : Nat} (h : Holds x D) : Holds x (C ||| D) := by
  obtain ⟨l, hl, hx⟩ := h
  exact ⟨l, by simp [Nat.testBit_or, hl], hx⟩

/-- Degree condition: the cycle uses exactly two of the three edges at each vertex. -/
theorem holds_vertex (hp : p.IsHamiltonianCycle) (v : Fin 54) (n i j k a' b' c' : Nat)
    (hv : nbrs v.1 = [(a', i), (b', j), (c', k)]) : Holds (InCycle p) (vertexClause n i j k) := by
  obtain ⟨a, b, c, i', j', k', hv', hab, hac, hbc, hN⟩ := neighbors v
  have h2 := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
  have hsub : p.toSubgraph.neighborSet v ⊆ {a, b, c} := hN ▸ p.toSubgraph.neighborSet_subset v
  have key : ∀ (w : Fin 54) (m : Nat), (w.1, m) ∈ nbrs v.1 →
      (InCycle p m ↔ w ∈ p.toSubgraph.neighborSet v) := by
    intro w m hm
    rw [inCycle_iff hm, vertex_val, Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges]
  have hi := key a i' (by simp [hv'])
  have hj := key b j' (by simp [hv'])
  have hk := key c k' (by simp [hv'])
  rw [hv'] at hv
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hv
  obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, -, rfl⟩ := hv
  -- with two edges missing, at most one neighbour would remain
  have two : ∀ y z w : Fin 54, ({a, b, c} : Set (Fin 54)) ⊆ {y, z, w} →
      y ∈ p.toSubgraph.neighborSet v ∨ z ∈ p.toSubgraph.neighborSet v := by
    intro y z w hs
    by_contra hcon
    rw [not_or] at hcon
    have h1 : p.toSubgraph.neighborSet v ⊆ {w} := by
      intro t ht
      rcases hs (hsub ht) with rfl | rfl | h
      · exact absurd ht hcon.1
      · exact absurd ht hcon.2
      · exact h
    have := Set.ncard_le_ncard h1 (Set.finite_singleton w)
    rw [h2, Set.ncard_singleton] at this
    omega
  have three : ¬ (a ∈ p.toSubgraph.neighborSet v ∧ b ∈ p.toSubgraph.neighborSet v ∧
      c ∈ p.toSubgraph.neighborSet v) := by
    rintro ⟨ha, hb, hc⟩
    have h1 : ({a, b, c} : Set (Fin 54)) ⊆ p.toSubgraph.neighborSet v := by
      rintro t (rfl | rfl | rfl) <;> assumption
    have := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [h2, Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at this
    omega
  have pair : ∀ {y z : Fin 54} {m m' : Nat}, (InCycle p m ↔ y ∈ p.toSubgraph.neighborSet v) →
      (InCycle p m' ↔ z ∈ p.toSubgraph.neighborSet v) →
      (y ∈ p.toSubgraph.neighborSet v ∨ z ∈ p.toSubgraph.neighborSet v) →
      Holds (InCycle p) (2 ^ (2 * m) ||| 2 ^ (2 * m')) := by
    rintro y z m m' h h' (hy | hz)
    · exact holds_or_left (holds_bit ((litTrue_even _ _).2 (h.2 hy)))
    · exact holds_or_right (holds_bit ((litTrue_even _ _).2 (h'.2 hz)))
  unfold vertexClause
  split
  · exact pair hi hj (two a b c subset_rfl)
  · exact pair hj hk (two b c a (by rintro t (rfl | rfl | rfl) <;> simp))
  · exact pair hi hk (two a c b (by rintro t (rfl | rfl | rfl) <;> simp))
  · rw [← hi, ← hj, ← hk] at three
    by_cases h1 : InCycle p i'
    · by_cases h3 : InCycle p j'
      · exact holds_or_right (holds_or_right (holds_bit ((litTrue_odd _ _).2 fun h => three ⟨h1, h3, h⟩)))
      · exact holds_or_right (holds_or_left (holds_bit ((litTrue_odd _ _).2 h3)))
    · exact holds_or_left (holds_bit ((litTrue_odd _ _).2 h1))

/-- Connection: the cycle crosses the boundary of every proper vertex set containing `0`. -/
theorem holds_cut (hp : p.IsHamiltonianCycle) (S : Nat) (w : Fin 54)
    (h0 : S.testBit 0 = true) (hw : S.testBit w.1 = false) :
    Holds (InCycle p) (boundary S edges 0) := by
  have h0s : (0 : Fin 54) ∈ p.support := hp.mem_support 0
  have hws : w ∈ (p.rotate 0 h0s).support := (hp.rotate h0s).mem_support w
  obtain ⟨d, hd, hd1, hd2⟩ := ((p.rotate 0 h0s).takeUntil w hws).exists_boundary_dart
    {v : Fin 54 | S.testBit v.1 = true} h0 (by simp [hw])
  have hde : s(d.fst, d.snd) ∈ p.edges := by
    have h1 : d.edge ∈ ((p.rotate 0 h0s).takeUntil w hws).edges := List.mem_map_of_mem hd
    have h2 := (Walk.isSubwalk_takeUntil _ hws).edges_subset h1
    exact (Walk.rotate_edges p 0 h0s).mem_iff.1 h2
  obtain ⟨q, hq, hqv⟩ := List.mem_map.1 ((adj_iff _ _).1 d.adj)
  have hen : InCycle p q.2 := by
    rw [inCycle_iff hq, hqv, vertex_val]; exact hde
  obtain ⟨-, hlt, hor⟩ := nbrs_spec _ d.fst.2 q hq
  have hl : edges.length = 81 := by decide +kernel
  have hget : edges[q.2]'(by omega) = edge q.2 := (edge_eq _).symm
  have hd1' : S.testBit d.fst.1 = true := hd1
  have hd2' : S.testBit d.snd.1 = false := by simpa using hd2
  have hb := testBit_boundary S edges 0 q.2 (by omega) (by
    rw [hget]
    rcases hor with h | h <;> rw [h, hqv] <;> simp [hd1', hd2'])
  rw [Nat.zero_add] at hb
  exact ⟨_, hb, (litTrue_even _ _).2 hen⟩

theorem holds_base (hp : p.IsHamiltonianCycle) (C : Nat) (o : Origin) (h : isBase C o = true) :
    Holds (InCycle p) C := by
  cases o with
  | vertex v n =>
    simp only [isBase, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hv, h⟩ := h
    split at h
    · rename_i a' i b' j c' k heq
      rw [Nat.eq_of_beq_eq_true h]
      exact holds_vertex hp ⟨v, hv⟩ n i j k a' b' c' heq
    · simp at h
  | cut S w =>
    simp only [isBase, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h0, hw⟩, hSw⟩, h⟩ := h
    rw [Nat.eq_of_beq_eq_true h]
    exact holds_cut hp S ⟨w, hw⟩ h0 hSw

end

/-- `G` is not Hamiltonian. -/
theorem not_isHamiltonian : ¬ G.IsHamiltonian := by
  intro h
  obtain ⟨a, p, hp⟩ := h (by simp)
  have hb : ∀ i < origins.length, Holds (InCycle p) (clause clauses i) := fun i hi =>
    checkBase_sound (holds_base hp) origins 0 checkBase_cert i (Nat.zero_le _) (by omega)
  have hu := last_clause
  have := checkLemmas_sound steps _ hb checkLemmas_cert (origins.length + steps.length - 1) (by omega)
  rw [hu.1] at this
  exact not_holds_zero _ this

end EllinghamHorton
