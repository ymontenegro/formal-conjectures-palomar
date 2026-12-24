/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Cycle
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Card
public import GallaiCircuits.Duality
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Covering a strong digraph by circuits

The dual solution is the indicator function of a stable set, and the optimal circulation decomposes
into at most as many circuits as its weight.
-/

@[expose] public section

namespace Gallai

theorem isChain_of_walk {V : Type*} {Adj : V → V → Prop} {l : List (V × V)} {x y : V}
    (h : Walk x l y) (ha : ∀ s ∈ l, Adj s.1 s.2) : (l.map Prod.fst ++ [y]).IsChain Adj := by
  induction l generalizing x with
  | nil => simp
  | cons s l ih =>
    have h1 := ih h.2 fun t ht => ha t (List.mem_cons_of_mem _ ht)
    have h2 := ha s List.mem_cons_self
    cases l with
    | nil =>
      have : s.2 = y := h.2
      simpa [← this] using h2
    | cons t l =>
      have h3 : t.1 = s.2 := h.2.1
      simp only [List.map_cons, List.cons_append] at h1 ⊢
      exact List.IsChain.cons_cons (h3 ▸ h2) h1

/-- The list of vertices of a circuit, as a `Cycle`. -/
theorem IsCirc.cycle {V : Type*} {Adj : V → V → Prop} (hirr : ∀ v, ¬ Adj v v)
    {l : List (V × V)} (hl : IsCirc Adj l) :
    (l.map Prod.fst : Cycle V).Nontrivial ∧ (l.map Prod.fst : Cycle V).Nodup ∧
      (l.map Prod.fst : Cycle V).Chain Adj := by
  obtain ⟨x, hx⟩ := hl.closed
  have hnd : (l.map Prod.fst : Cycle V).Nodup := hl.nodup
  have hne := hl.ne
  have hadj := hl.adj
  cases l with
  | nil => exact absurd rfl hne
  | cons s l =>
    refine ⟨?_, hnd, ?_⟩
    · have h1 := tgt_mem_closed hx (s := s) List.mem_cons_self
      have h2 : s.1 ≠ s.2 := fun h => hirr s.1 (by
        have := hadj s List.mem_cons_self
        rwa [← h] at this)
      exact ⟨s.1, s.2, h2, by simp, h1⟩
    · have h0 : s.1 = x := hx.1
      have := isChain_of_walk hx hadj
      rw [← h0] at this
      simpa using this

open Finset in
/-- A strong digraph on at least two vertices with no stable set of more than `k` vertices is
covered by at most `k` circuits. -/
theorem gallai_circuit_cover {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v) (k : ℕ)
    (hk : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D.Adj u v) → S.card ≤ k) :
    ∃ C : Finset (Cycle V), C.card ≤ k ∧
      (∀ c ∈ C, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj) ∧ ∀ v, ∃ c ∈ C, v ∈ c := by
  classical
  -- loops are discarded
  let A : V → V → Prop := fun u v => D.Adj u v ∧ u ≠ v
  have hA : ∀ u v, Relation.ReflTransGen A u v := fun u v => by
    induction hD u v with
    | refl => exact .refl
    | @tail b c _ h ih =>
      by_cases hbc : b = c
      · exact hbc ▸ ih
      · exact ih.tail ⟨h, hbc⟩
  obtain ⟨w, hw, hcoh⟩ := exists_coherent hA
  obtain ⟨f, hf, y, hy0, hfy, hyC⟩ := exists_dual hA hw
  -- each arc has at most one unit of `y` on its two ends
  have hpair : ∀ u v, A u v → y u + y v ≤ 1 := fun u v huv => by
    obtain ⟨l, hl, hm, hl1⟩ := hcoh u v huv
    obtain ⟨x, hx⟩ := hl.closed
    have hu : u ∈ l.map Prod.fst := List.mem_map.2 ⟨_, hm, rfl⟩
    have hv : v ∈ l.map Prod.fst := tgt_mem_closed hx hm
    have h1 := hyC l hl
    rw [← List.sum_toFinset _ hl.nodup] at h1
    have h2 : ∑ z ∈ {u, v}, y z ≤ ∑ z ∈ (l.map Prod.fst).toFinset, y z :=
      sum_le_sum_of_subset_of_nonneg (by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact List.mem_toFinset.2 hu
        · rw [mem_singleton.1 hz]; exact List.mem_toFinset.2 hv) fun z _ _ => hy0 z
    rw [sum_pair huv.2] at h2
    linarith
  have hy1 : ∀ v, y v ≤ 1 := fun v => by
    obtain ⟨q, hq⟩ := exists_ne v
    rcases Relation.ReflTransGen.cases_head (hA v q) with h | ⟨c, hc, -⟩
    · exact absurd h.symm hq
    · linarith [hpair v c hc, hy0 c]
  have hle : ∑ v, y v ≤ k := by
    have h1 := hk (univ.filter fun v => y v = 1) (by
      intro u hu v hv huv hadj
      have := hpair u v ⟨hadj, huv⟩
      rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2] at this
      omega)
    have h2 : ∑ v, y v = ((univ.filter fun v => y v = 1).card : ℤ) := by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun v _ => ?_
      have := hy0 v
      have := hy1 v
      split_ifs <;> omega
    rw [h2]; exact_mod_cast h1
  obtain ⟨M, hM, hlen, hcov⟩ := decomp hw f hf.nonneg hf.supp hf.bal
  refine ⟨(M.map fun l => (l.map Prod.fst : Cycle V)).toFinset, ?_, ?_, fun v => ?_⟩
  · have h1 := List.toFinset_card_le (M.map fun l => (l.map Prod.fst : Cycle V))
    rw [List.length_map] at h1
    omega
  · intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    obtain ⟨h1, h2, h3⟩ := (hM l hl).cycle fun v hv => hv.2 rfl
    exact ⟨h1, h2, h3.imp fun _ _ h => h.1⟩
  · obtain ⟨q, -, hq⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℤ)) (g := f v)
      (by have := hf.cover v; simp; omega)
    obtain ⟨l, hl, hm⟩ := hcov v q hq
    exact ⟨_, List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩),
      Cycle.mem_coe_iff.2 (List.mem_map.2 ⟨_, hm, rfl⟩)⟩

/-- The bound in terms of the stability number `α(D)`. -/
theorem gallai_alfa {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v) :
    ∃ C : Finset (Cycle V), C.card ≤ D.toSimpleGraphInclusive.indepNum ∧
      (∀ c ∈ C, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj) ∧ ∀ v, ∃ c ∈ C, v ∈ c := by
  refine gallai_circuit_cover D hD _ fun S hS => ?_
  have h : D.toSimpleGraphInclusive.IsIndepSet (S : Set V) := by
    intro u hu v hv huv hadj
    rcases (SimpleGraph.fromRel_adj _ _ _).1 hadj with ⟨_, h1 | h1⟩
    · exact hS u hu v hv huv h1
    · exact hS v hv u hu huv.symm h1
  exact h.card_le_indepNum

/-- Camion's theorem: the case in which any two distinct vertices are joined by an arc. -/
theorem camion {V : Type*} [Fintype V] [Nontrivial V] (D : Digraph V)
    (hD : ∀ u v, Relation.ReflTransGen D.Adj u v)
    (hT : ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u) :
    ∃ c : Cycle V, c.Nontrivial ∧ c.Nodup ∧ c.Chain D.Adj ∧ ∀ v, v ∈ c := by
  obtain ⟨C, h1, h2, h3⟩ := gallai_circuit_cover D hD 1 fun S hS => by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rcases hT a b hab with h | h
    · exact hS a ha b hb hab h
    · exact hS b hb a ha (Ne.symm hab) h
  obtain ⟨x, -⟩ := exists_pair_ne V
  obtain ⟨c, hc, -⟩ := h3 x
  obtain ⟨hn, hd, hch⟩ := h2 c hc
  refine ⟨c, hn, hd, hch, fun v => ?_⟩
  obtain ⟨d, hd, hv⟩ := h3 v
  exact Finset.card_le_one.1 h1 d hd c hc ▸ hv

end Gallai
