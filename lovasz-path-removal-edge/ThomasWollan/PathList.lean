/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Paths as vertex lists

`IsPathL G a b l`: the list `l` is the vertex sequence of a path of `G` from `a` to `b`
(consecutive vertices adjacent, no repetition). Cutting and gluing such lists is easier than
manipulating `SimpleGraph.Walk`s; `IsPathL.toWalk` / `IsPathL.ofWalk` convert.
-/

@[expose] public section

open SimpleGraph

namespace ThomasWollan

variable {V : Type*}

/-- `l` is the vertex list of a path of `G` from `a` to `b`. -/
structure IsPathL (G : SimpleGraph V) (a b : V) (l : List V) : Prop where
  chain : l.IsChain G.Adj
  nodup : l.Nodup
  head : l.head? = some a
  last : l.getLast? = some b

namespace IsPathL

variable {G H : SimpleGraph V} {a b c : V} {l l₁ l₂ : List V}

theorem ne_nil (h : IsPathL G a b l) : l ≠ [] := by
  rintro rfl
  have := h.head
  simp at this

theorem head_mem (h : IsPathL G a b l) : a ∈ l := List.mem_of_mem_head? h.head

theorem last_mem (h : IsPathL G a b l) : b ∈ l := List.mem_of_mem_getLast? h.last

theorem single (a : V) : IsPathL G a a [a] :=
  ⟨List.isChain_singleton a, List.nodup_singleton a, rfl, rfl⟩

theorem edge (h : G.Adj a b) : IsPathL G a b [a, b] :=
  ⟨List.isChain_cons_cons.2 ⟨h, List.isChain_singleton _⟩, by simp [h.ne], rfl, rfl⟩

theorem reverse (h : IsPathL G a b l) : IsPathL G b a l.reverse := by
  refine ⟨List.isChain_reverse.2 (h.chain.imp fun x y hxy => hxy.symm), List.nodup_reverse.2 h.nodup,
    ?_, ?_⟩
  · rw [List.head?_reverse]; exact h.last
  · rw [List.getLast?_reverse]; exact h.head

theorem mono (h : IsPathL G a b l) (hGH : G ≤ H) : IsPathL H a b l :=
  ⟨h.chain.imp fun _ _ hxy => hGH hxy, h.nodup, h.head, h.last⟩

theorem imp_on (h : IsPathL G a b l) (hGH : ∀ x ∈ l, ∀ y ∈ l, G.Adj x y → H.Adj x y) :
    IsPathL H a b l :=
  ⟨h.chain.imp_of_mem_imp (fun x y hx hy hxy => hGH x hx y hy hxy), h.nodup, h.head, h.last⟩

theorem eq_cons (h : IsPathL G a b l) : l = a :: l.tail := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have := h.head
  simp at this
  simp [this]

theorem eq_concat (h : IsPathL G a b l) : l = l.dropLast ++ [b] :=
  (List.dropLast_append_getLast? b h.last).symm

/-- A path list starting with `c :: l₂` after a prefix splits into two paths meeting at `c`. -/
theorem split (h : IsPathL G a b (l₁ ++ c :: l₂)) :
    IsPathL G a c (l₁ ++ [c]) ∧ IsPathL G c b (c :: l₂) := by
  have hch := h.chain
  have hnd := h.nodup
  have e : l₁ ++ c :: l₂ = (l₁ ++ [c]) ++ l₂ := by simp
  rw [e] at hch hnd
  have hch' := h.chain
  rw [List.isChain_append] at hch hch'
  refine ⟨⟨hch.1, (List.nodup_append.1 hnd).1, ?_, by simp⟩,
    ⟨hch'.2.1, (List.nodup_append.1 h.nodup).2.1, rfl, ?_⟩⟩
  · have := h.head
    cases l₁ <;> simp_all
  · have := h.last
    rw [List.getLast?_append] at this
    simpa using this

/-- Gluing two paths along a common end vertex `c`. -/
theorem glue' (h₁ : IsPathL G a c (l₁ ++ [c])) (h₂ : IsPathL G c b (c :: l₂))
    (hd : ∀ x ∈ l₁, x ∉ c :: l₂) : IsPathL G a b (l₁ ++ c :: l₂) := by
  have e : l₁ ++ c :: l₂ = (l₁ ++ [c]) ++ l₂ := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, List.isChain_append]
    refine ⟨h₁.chain, h₂.chain.tail, ?_⟩
    intro x hx y hy
    simp at hx
    subst hx
    have := h₂.chain
    rw [List.isChain_cons] at this
    exact this.1 y hy
  · rw [List.nodup_append]
    refine ⟨(List.nodup_append.1 h₁.nodup).1, h₂.nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact hd x hx hy
  · have := h₁.head
    cases l₁ <;> simp_all
  · have := h₂.last
    simp only [List.getLast?_append, List.getLast?_cons] at this ⊢
    simpa using this

/-- Gluing two paths `a → c` and `c → b` meeting only in `c`. -/
theorem glue (h₁ : IsPathL G a c l₁) (h₂ : IsPathL G c b l₂)
    (hd : ∀ x ∈ l₁, x ∈ l₂ → x = c) : IsPathL G a b (l₁.dropLast ++ l₂) := by
  have e1 := h₁.eq_concat
  have e2 := h₂.eq_cons
  rw [e2]
  rw [e1] at h₁
  rw [e2] at h₂
  refine glue' h₁ h₂ ?_
  intro x hx hx2
  have hxl : x ∈ l₁ := by rw [e1]; exact List.mem_append_left _ hx
  have hxl2 : x ∈ l₂ := by rw [e2]; exact hx2
  have hxc := hd x hxl hxl2
  subst hxc
  have hnd := h₁.nodup
  rw [List.nodup_append] at hnd
  exact hnd.2.2 x hx x (List.mem_singleton_self x) rfl

theorem cons (h : IsPathL G a b l) (hxa : G.Adj c a) (hc : c ∉ l) : IsPathL G c b (c :: l) := by
  have := glue (l₁ := [c, a]) (IsPathL.edge hxa) h (by
    intro x hx hxl
    simp at hx
    rcases hx with rfl | rfl
    · exact absurd hxl hc
    · rfl)
  simpa using this

/-! ### Walks -/

theorem exists_walk_of_chain :
    ∀ (l : List V) (a b : V), l.IsChain G.Adj → l.head? = some a → l.getLast? = some b →
      ∃ p : G.Walk a b, p.support = l
  | [], a, b, _, ha, _ => by simp at ha
  | [x], a, b, _, ha, hb => by
    simp at ha hb
    subst ha hb
    exact ⟨Walk.nil, rfl⟩
  | x :: y :: r, a, b, hc, ha, hb => by
    simp at ha
    subst ha
    rw [List.isChain_cons_cons] at hc
    obtain ⟨p, hp⟩ := exists_walk_of_chain (y :: r) y b hc.2 rfl (by simpa using hb)
    exact ⟨Walk.cons hc.1 p, by simp [hp]⟩

theorem toWalk (h : IsPathL G a b l) : ∃ p : G.Walk a b, p.IsPath ∧ p.support = l := by
  obtain ⟨p, hp⟩ := exists_walk_of_chain l a b h.chain h.head h.last
  exact ⟨p, (Walk.isPath_def p).2 (hp ▸ h.nodup), hp⟩

theorem ofWalk (p : G.Walk a b) (hp : p.IsPath) : IsPathL G a b p.support := by
  refine ⟨p.isChain_adj_support, (Walk.isPath_def p).1 hp, ?_, ?_⟩
  · cases p <;> simp
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]

/-- Every walk contains a path between its ends, using only its vertices. -/
theorem exists_of_walk [DecidableEq V] (p : G.Walk a b) :
    ∃ l, IsPathL G a b l ∧ (∀ x ∈ l, x ∈ p.support) ∧ l.length ≤ p.length + 1 := by
  refine ⟨p.bypass.support, ofWalk _ p.bypass_isPath, fun x hx =>
    p.support_bypass_subset_support hx, ?_⟩
  rw [Walk.length_support]
  have := p.length_bypass_le_length
  omega

/-- Every chain from `a` to `b` contains a path from `a` to `b`. -/
theorem exists_of_chain [DecidableEq V] (hc : l.IsChain G.Adj) (ha : l.head? = some a)
    (hb : l.getLast? = some b) :
    ∃ l', IsPathL G a b l' ∧ (∀ x ∈ l', x ∈ l) ∧ l'.length ≤ l.length := by
  obtain ⟨p, hp⟩ := exists_walk_of_chain l a b hc ha hb
  obtain ⟨l', h1, h2, h3⟩ := exists_of_walk p
  refine ⟨l', h1, fun x hx => hp ▸ h2 x hx, ?_⟩
  rw [← hp, Walk.length_support]
  exact h3

end IsPathL

theorem mem_of_mem_dropLast_append {l₁ l₂ : List V} {x : V} (h : x ∈ l₁.dropLast ++ l₂) :
    x ∈ l₁ ∨ x ∈ l₂ := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.dropLast_subset _ h)
  · exact Or.inr h

/-- Vertices of a chain starting in a set closed under `R` stay in it. -/
theorem chain_mem_of_closed {R : V → V → Prop} {B : Set V} (hcl : ∀ x y, x ∈ B → R x y → y ∈ B) :
    ∀ (l : List V) (a : V), l.IsChain R → l.head? = some a → a ∈ B → ∀ x ∈ l, x ∈ B
  | [], _, _, _, _, x, hx => by simp at hx
  | [y], a, _, hh, ha, x, hx => by
    simp at hh hx
    rw [hx, hh]
    exact ha
  | y :: z :: r, a, hc, hh, ha, x, hx => by
    simp at hh
    subst hh
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact chain_mem_of_closed hcl (z :: r) z hc.2 rfl (hcl _ _ ha hc.1) x hx

/-! ### First and last vertices in a set -/

theorem exists_first (p : V → Prop) [DecidablePred p] :
    ∀ l : List V, (∃ x ∈ l, p x) →
      ∃ l₁ c l₂, l = l₁ ++ c :: l₂ ∧ p c ∧ ∀ x ∈ l₁, ¬ p x
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · have h' : ∃ x ∈ l, p x := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hpx ha
        · exact ⟨x, hx, hpx⟩
      obtain ⟨l₁, c, l₂, e, hc, h1⟩ := exists_first p l h'
      refine ⟨a :: l₁, c, l₂, by simp [e], hc, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact h1 x hx

theorem exists_last (p : V → Prop) [DecidablePred p] (l : List V) (h : ∃ x ∈ l, p x) :
    ∃ l₁ c l₂, l = l₁ ++ c :: l₂ ∧ p c ∧ ∀ x ∈ l₂, ¬ p x := by
  obtain ⟨m₁, c, m₂, e, hc, h1⟩ := exists_first p l.reverse (by simpa using h)
  refine ⟨m₂.reverse, c, m₁.reverse, ?_, hc, fun x hx => h1 x (by simpa using hx)⟩
  have := congrArg List.reverse e
  simpa using this

end ThomasWollan
