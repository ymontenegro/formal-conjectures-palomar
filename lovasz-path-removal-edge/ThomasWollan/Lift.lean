/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThomasWollan.Linkage

/-!
# Lifting linkages

* `linkedL_of_clique` (P1): let `S = A ∩ B` with `(G[B], S)` linked, and let `G'` be a graph whose
  edges are edges of `G[A]` or pairs inside `S` (e.g. `G[A]` plus a clique on `S`). Then a linkage
  of `(G', Y)` with `Y ⊆ A` gives a linkage of `(G, Y)`: each path is cut at its first and last
  vertex of `S`, and the middle part is replaced by a path of the linkage of `(G[B], S)`.
* `linkedL_of_contract` (P4): a linkage of `G/uv` (`u ∉ Y` merged into `v`) gives a linkage of `G`.
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*}

theorem IsPathL.mem_of_closed {G : SimpleGraph V} {B : Finset V} {a b : V} {l : List V}
    (h : IsPathL G a b l) (ha : a ∈ B) (hcl : ∀ x y, x ∈ B → G.Adj x y → y ∈ B) :
    ∀ x ∈ l, x ∈ B :=
  chain_mem_of_closed (B := (B : Set V)) hcl l a h.chain h.head ha

/-- Every vertex of a chain other than its head has a predecessor adjacent to it. -/
theorem chain_mem_cases {R : V → V → Prop} :
    ∀ l : List V, l.IsChain R → ∀ x ∈ l, l.head? = some x ∨ ∃ y ∈ l, R y x
  | [], _, x, hx => by simp at hx
  | [a], _, x, hx => by simp at hx; simp [hx]
  | a :: b :: r, hc, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · rcases chain_mem_cases (b :: r) hc.2 x hx with h | ⟨y, hy, hyx⟩
      · simp at h
        subst h
        exact Or.inr ⟨a, by simp, hc.1⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyx⟩

/-- **Clique lift (P1).** -/
theorem linkedL_of_clique [DecidableEq V] {G G' : SimpleGraph V} {A B Y : Finset V}
    (hG' : ∀ u v, G'.Adj u v → (G.Adj u v ∧ u ∈ A ∧ v ∈ A) ∨ (u ∈ A ∩ B ∧ v ∈ A ∩ B))
    (hY : Y ⊆ A) (hB : LinkedL (rs G B) (A ∩ B)) (h : LinkedL G' Y) : LinkedL G Y := by
  classical
  intro n I s t hXI hD
  obtain ⟨P, hP⟩ := h n I s t hXI hD
  set S := A ∩ B with hS
  have hPA : ∀ i ∈ I, ∀ x ∈ P i, x ∈ A := fun i hi =>
    (hP.path i hi).mem_of_closed (hY (hXI i hi).1) (fun x y _ hxy => by
      rcases hG' x y hxy with h | h
      · exact h.2.2
      · exact (mem_inter.1 h.2).1)
  let two : Fin n → Prop := fun i => ∃ x ∈ P i, ∃ y ∈ P i, x ≠ y ∧ x ∈ S ∧ y ∈ S
  have hdec : ∀ i, ∃ (l₁ : List V) (a : V) (m : List V) (b : V) (l₂ : List V),
      two i → P i = l₁ ++ a :: (m ++ b :: l₂) ∧ a ∈ S ∧ b ∈ S ∧ (∀ x ∈ l₁, x ∉ S) ∧
        (∀ x ∈ l₂, x ∉ S) := by
    intro i
    by_cases h2 : two i
    · obtain ⟨x, hx, y, hy, hxy, hxS, hyS⟩ := h2
      obtain ⟨l₁, a, r, e, ha, h1⟩ := exists_first (· ∈ S) (P i) ⟨x, hx, hxS⟩
      have hr : ∃ w ∈ r, w ∈ S := by
        have hxr : x ∈ l₁ ++ a :: r := e ▸ hx
        have hyr : y ∈ l₁ ++ a :: r := e ▸ hy
        simp only [List.mem_append, List.mem_cons] at hxr hyr
        rcases hxr with hx1 | rfl | hx1
        · exact absurd hxS (h1 x hx1)
        · rcases hyr with hy1 | rfl | hy1
          · exact absurd hyS (h1 _ hy1)
          · exact absurd rfl hxy
          · exact ⟨y, hy1, hyS⟩
        · exact ⟨x, hx1, hxS⟩
      obtain ⟨m, b, l₂, e', hb, h2'⟩ := exists_last (· ∈ S) r hr
      exact ⟨l₁, a, m, b, l₂, fun _ => ⟨by rw [e, e'], ha, hb, h1, h2'⟩⟩
    · exact ⟨[], s i, [], s i, [], fun h => absurd h h2⟩
  choose l₁ a m b l₂ hdec using hdec
  set I' := I.filter two with hI'
  have hmemI' : ∀ i ∈ I', i ∈ I ∧ two i := fun i hi => mem_filter.1 hi
  -- `a i`, `b i` lie on `P i`
  have haP : ∀ i ∈ I', a i ∈ P i := fun i hi => by
    rw [(hdec i (hmemI' i hi).2).1]; simp
  have hbP : ∀ i ∈ I', b i ∈ P i := fun i hi => by
    rw [(hdec i (hmemI' i hi).2).1]; simp
  have hab : ∀ i ∈ I', a i ≠ b i := fun i hi => by
    have hnd := (hP.path i (hmemI' i hi).1).nodup
    rw [(hdec i (hmemI' i hi).2).1] at hnd
    intro hab'
    have := (List.nodup_append.1 hnd).2.1
    rw [List.nodup_cons] at this
    exact this.1 (by rw [hab']; simp)
  have hdist : Dist I' a b := by
    intro i hi j hj
    refine ⟨fun h' => ?_, fun hij => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · by_cases hij : i = j
      · subst hij; exact hab i hi h'
      · exact hP.disj i (hmemI' i hi).1 j (hmemI' j hj).1 hij _ (haP i hi) (h' ▸ hbP j hj)
    · exact hP.disj i (hmemI' i hi).1 j (hmemI' j hj).1 hij _ (haP i hi) (h' ▸ haP j hj)
    · exact hP.disj i (hmemI' i hi).1 j (hmemI' j hj).1 hij _ (hbP i hi) (h' ▸ hbP j hj)
  obtain ⟨Q, hQ⟩ := hB n I' a b (fun i hi => ⟨(hdec i (hmemI' i hi).2).2.1,
    (hdec i (hmemI' i hi).2).2.2.1⟩) hdist
  have hQB : ∀ i ∈ I', ∀ x ∈ Q i, x ∈ B := fun i hi =>
    (hQ.path i hi).mem_of_rs (mem_inter.1 (hdec i (hmemI' i hi).2).2.1).2
  -- the new paths
  let N : Fin n → List V := fun i =>
    if two i then (l₁ i ++ [a i]).dropLast ++ ((Q i).dropLast ++ (b i :: l₂ i)) else P i
  have hNsub : ∀ i ∈ I, ∀ x ∈ N i, x ∈ P i ∨ (i ∈ I' ∧ x ∈ Q i) := by
    intro i hi x hx
    by_cases h2 : two i
    · have hi' : i ∈ I' := mem_filter.2 ⟨hi, h2⟩
      simp only [N, h2, ite_true] at hx
      have e := (hdec i h2).1
      rcases mem_of_mem_dropLast_append hx with h | h
      · left; rw [e]; simp only [List.mem_append, List.mem_singleton] at h ⊢
        rcases h with h | h
        · exact Or.inl h
        · subst h; simp
      rcases mem_of_mem_dropLast_append h with h | h
      · exact Or.inr ⟨hi', h⟩
      · left; rw [e]; simp only [List.mem_append, List.mem_cons] at h ⊢
        rcases h with h | h
        · subst h; simp
        · simp [h]
    · simp only [N, h2, ite_false] at hx
      exact Or.inl hx
  -- pieces of `P i` with at most one vertex in `S` are paths of `G`
  have hGpiece : ∀ i ∈ I, ∀ (c d : V) (l : List V), IsPathL G' c d l → (∀ x ∈ l, x ∈ P i) →
      (∀ x ∈ l, ∀ y ∈ l, x ∈ S → y ∈ S → x = y) → IsPathL G c d l := by
    intro i hi c d l hl hlP hlS
    refine hl.imp_on fun x hx y hy hxy => ?_
    rcases hG' x y hxy with h' | h'
    · exact h'.1
    · exact absurd (hlS x hx y hy h'.1 h'.2) (G'.ne_of_adj hxy)
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h2 : two i
    · have hi' : i ∈ I' := mem_filter.2 ⟨hi, h2⟩
      simp only [N, h2, ite_true]
      obtain ⟨e, haS, hbS, h1, h2'⟩ := hdec i h2
      have hp := hP.path i hi
      rw [e] at hp
      have hpl := hp.split.1
      have e2 : l₁ i ++ a i :: (m i ++ b i :: l₂ i) = (l₁ i ++ a i :: m i) ++ b i :: l₂ i := by
        simp
      rw [e2] at hp
      have hpr := hp.split.2
      have hsubP : ∀ x, x ∈ l₁ i ++ a i :: (m i ++ b i :: l₂ i) → x ∈ P i := fun x hx => e ▸ hx
      have hL : IsPathL G (s i) (a i) (l₁ i ++ [a i]) := by
        refine hGpiece i hi _ _ _ hpl (fun x hx => hsubP x (by simp at hx ⊢; tauto)) ?_
        intro x hx y hy hxS hyS
        simp only [List.mem_append, List.mem_singleton] at hx hy
        rcases hx with hx | rfl
        · exact absurd hxS (h1 x hx)
        rcases hy with hy | rfl
        · exact absurd hyS (h1 y hy)
        rfl
      have hR : IsPathL G (b i) (t i) (b i :: l₂ i) := by
        refine hGpiece i hi _ _ _ hpr (fun x hx => hsubP x (by simp at hx ⊢; tauto)) ?_
        intro x hx y hy hxS hyS
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · rfl
          · exact absurd hyS (h2' y hy)
        · exact absurd hxS (h2' x hx)
      have hM : IsPathL G (a i) (b i) (Q i) := (hQ.path i hi').mono (rs_le G B)
      have hnd := hp.nodup
      have hdisjLR : ∀ x ∈ l₁ i ++ [a i], x ∉ b i :: l₂ i := by
        intro x hx hx'
        rw [List.nodup_append] at hnd
        exact hnd.2.2 x (by simp at hx ⊢; tauto) x hx' rfl
      have hMR : IsPathL G (a i) (t i) ((Q i).dropLast ++ (b i :: l₂ i)) := by
        refine IsPathL.glue hM hR ?_
        intro x hx hx'
        rcases List.mem_cons.1 hx' with rfl | hx'
        · rfl
        · exact absurd (mem_inter.2 ⟨hPA i hi x (hsubP x (by simp [hx'])), hQB i hi' x hx⟩)
            (h2' x hx')
      refine IsPathL.glue hL hMR ?_
      intro x hx hx'
      rcases mem_of_mem_dropLast_append hx' with h | h
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact absurd (mem_inter.2 ⟨hPA i hi x (hsubP x (by simp [hx])), hQB i hi' x h⟩)
            (h1 x hx)
        · exact hx
      · exact absurd h (hdisjLR x hx)
    · simp only [N, h2, ite_false]
      refine hGpiece i hi _ _ _ (hP.path i hi) (fun x hx => hx) ?_
      intro x hx y hy hxS hyS
      by_contra hne
      exact h2 ⟨x, hx, y, hy, hne, hxS, hyS⟩
  · intro i hi x hx hxY
    rcases hNsub i hi x hx with h | ⟨hi', h⟩
    · exact hP.avoid i hi x h hxY
    · have hxS : x ∈ S := mem_inter.2 ⟨hY hxY, hQB i hi' x h⟩
      rcases hQ.avoid i hi' x h hxS with h' | h'
      · subst h'; exact hP.avoid i hi _ (haP i hi') hxY
      · subst h'; exact hP.avoid i hi _ (hbP i hi') hxY
  · intro i hi j hj hij x hx hx'
    have key : ∀ i ∈ I, ∀ j ∈ I', i ≠ j → x ∈ P i → x ∈ Q j → False := by
      intro i hi j hj hij hxP hxQ
      have hxS : x ∈ S := mem_inter.2 ⟨hPA i hi x hxP, hQB j hj x hxQ⟩
      rcases hQ.avoid j hj x hxQ hxS with h' | h'
      · subst h'; exact hP.disj i hi j (hmemI' j hj).1 hij _ hxP (haP j hj)
      · subst h'; exact hP.disj i hi j (hmemI' j hj).1 hij _ hxP (hbP j hj)
    rcases hNsub i hi x hx with h1 | ⟨hi', h1⟩ <;> rcases hNsub j hj x hx' with h2 | ⟨hj', h2⟩
    · exact hP.disj i hi j hj hij x h1 h2
    · exact key i hi j hj' hij h1 h2
    · exact key j hj i hi' (Ne.symm hij) h2 h1
    · exact hQ.disj i hi' j hj' hij x h1 h2

/-- Replacing contracted edges: a chain of `G'` (whose edges are edges of `G` or come from the
contraction of `uv` into `v`) gives a chain of `G` through `u`. -/
theorem chain_expand {G G' : SimpleGraph V} {u v : V}
    (hG' : ∀ x y, G'.Adj x y → G.Adj x y ∨ (x = v ∧ G.Adj u y) ∨ (y = v ∧ G.Adj u x))
    (huv : G.Adj u v) : ∀ l : List V, l.IsChain G'.Adj →
      ∃ l' : List V, l'.IsChain G.Adj ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧
        ∀ x ∈ l', x ∈ l ∨ (x = u ∧ v ∈ l)
  | [], _ => ⟨[], List.IsChain.nil, rfl, rfl, by simp⟩
  | [x], _ => ⟨[x], List.isChain_singleton x, rfl, rfl, by simp⟩
  | x :: y :: r, hc => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨l', hl', hh, hl, hm⟩ := chain_expand hG' huv (y :: r) hc.2
    obtain ⟨t, rfl⟩ : ∃ t, l' = y :: t := by
      cases l' with
      | nil => simp at hh
      | cons z t => simp at hh; exact ⟨t, by rw [hh]⟩
    have hm' : ∀ z ∈ y :: t, z ∈ x :: y :: r ∨ (z = u ∧ v ∈ x :: y :: r) := by
      intro z hz
      rcases hm z hz with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨h.1, List.mem_cons_of_mem _ h.2⟩
    rcases hG' x y hc.1 with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨x :: y :: t, List.isChain_cons_cons.2 ⟨h, hl'⟩, rfl, by simpa using hl, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · simp
      · exact hm' z hz
    · refine ⟨x :: u :: y :: t, List.isChain_cons_cons.2 ⟨huv.symm,
        List.isChain_cons_cons.2 ⟨h, hl'⟩⟩, rfl, by simpa using hl, ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · simp
      · simp
      · exact hm' z (by simpa using hz)
    · refine ⟨x :: u :: y :: t, List.isChain_cons_cons.2 ⟨h.symm,
        List.isChain_cons_cons.2 ⟨huv, hl'⟩⟩, rfl, by simpa using hl, ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · simp
      · simp
      · exact hm' z (by simpa using hz)

/-- **Contraction lift (P4).** If `G'` arises from `G` by contracting the edge `uv` into `v`
(every edge of `G'` avoids `u` and is an edge of `G` or comes from an edge `uy` of `G`), and
`u ∉ Y`, then a linkage of `(G', Y)` gives a linkage of `(G, Y)`. -/
theorem linkedL_of_contract [DecidableEq V] {G G' : SimpleGraph V} {Y : Finset V} {u v : V}
    (hG' : ∀ x y, G'.Adj x y → x ≠ u ∧ (G.Adj x y ∨ (x = v ∧ G.Adj u y) ∨ (y = v ∧ G.Adj u x)))
    (huv : G.Adj u v) (huY : u ∉ Y) (h : LinkedL G' Y) : LinkedL G Y := by
  intro n I s t hXI hD
  obtain ⟨P, hP⟩ := h n I s t hXI hD
  have hex : ∀ i, ∃ l, i ∈ I → IsPathL G (s i) (t i) l ∧ ∀ x ∈ l, x ∈ P i ∨ (x = u ∧ v ∈ P i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨l', hl', hh, hl, hm⟩ := chain_expand (fun x y hxy => (hG' x y hxy).2) huv (P i)
        (hP.path i hi).chain
      obtain ⟨l, hp, hsub, -⟩ := IsPathL.exists_of_chain hl' (hh.trans (hP.path i hi).head)
        (hl.trans (hP.path i hi).last)
      exact ⟨l, fun _ => ⟨hp, fun x hx => hm x (hsub x hx)⟩⟩
    · exact ⟨[], fun h' => absurd h' hi⟩
  choose N hN using hex
  have huP : ∀ j ∈ I, u ∉ P j := by
    intro j hj hu
    rcases chain_mem_cases (P j) (hP.path j hj).chain u hu with h' | ⟨y, -, hyu⟩
    · rw [(hP.path j hj).head] at h'
      cases h'
      exact huY (hXI j hj).1
    · exact (hG' u y hyu.symm).1 rfl
  refine ⟨N, fun i hi => (hN i hi).1, ?_, ?_⟩
  · intro i hi x hx hxY
    rcases (hN i hi).2 x hx with h' | h'
    · exact hP.avoid i hi x h' hxY
    · exact absurd (h'.1 ▸ hxY) huY
  · intro i hi j hj hij x hx hx'
    rcases (hN i hi).2 x hx with h1 | h1 <;> rcases (hN j hj).2 x hx' with h2 | h2
    · exact hP.disj i hi j hj hij x h1 h2
    · exact huP i hi (h2.1 ▸ h1)
    · exact huP j hj (h1.1 ▸ h2)
    · exact hP.disj i hi j hj hij v h1.2 h2.2

end ThomasWollan
