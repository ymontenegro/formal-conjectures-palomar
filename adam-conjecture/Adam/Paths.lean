/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Anchored
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting paths by their first step

At an available starting vertex, take one outgoing arc and remove the
starting vertex from the available set. When the endpoints coincide,
the singleton list is the only simple path.
-/

@[expose] public section

namespace AdamConjecture

variable {V : Type*} {G H : Digraph V} {S : Set V} {s t : V}

theorem paths_congr (h : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y) :
    paths G S s t = paths H S s t := by
  ext l
  have chain (hl : ∀ x ∈ l, x ∈ S) : l.IsChain G.Adj ↔ l.IsChain H.Adj := by
    simp only [List.isChain_iff_getElem]
    exact forall_congr' fun i => forall_congr' fun hi =>
      h _ (hl _ (List.getElem_mem (by omega))) _ (hl _ (List.getElem_mem hi))
  by_cases hl : ∀ x ∈ l, x ∈ S
  · simp [paths, chain hl]
  · simp [paths, hl]

theorem paths_blocked (G : Digraph V) (t : V) (h : s ∉ S) :
    paths G S s t = ∅ := by
  ext l
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hl
  exact h (hl.2.2.2.2 s (List.mem_of_mem_head? hl.1))

theorem paths_self (G : Digraph V) (h : s ∈ S) : paths G S s s = {[s]} := by
  ext l
  constructor
  · rintro ⟨hs, ht, hn, -, -⟩
    match l with
    | [] => simp at hs
    | [x] => simpa using hs
    | x :: y :: l =>
      simp only [List.head?_cons, Option.some.injEq] at hs
      subst x
      rw [List.getLast?_cons_cons] at ht
      exact (hn.notMem (List.mem_of_mem_getLast? ht)).elim
  · rintro rfl
    simp [paths, h]

theorem paths_step (hs : s ∈ S) (hne : s ≠ t) (T : Finset V)
    (inside : ∀ x ∈ T, G.Adj s x)
    (cover : ∀ x ∈ S, G.Adj s x → x ∈ T) :
    paths G S s t = ⋃ x ∈ T, List.cons s '' paths G (S \ {s}) x t := by
  ext l
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hh, ht, hn, hc, ha⟩
    match l with
    | [] => simp at hh
    | [x] => simp at hh ht; exact (hne (hh.symm.trans ht)).elim
    | x :: y :: l =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst x
      rw [List.getLast?_cons_cons] at ht
      obtain ⟨hadj, htail⟩ := List.isChain_cons_cons.mp hc
      refine ⟨y, cover y (ha y (by simp)) hadj, y :: l,
        ⟨rfl, ht, hn.of_cons, htail, ?_⟩, rfl⟩
      intro w hw
      exact ⟨ha w (List.mem_cons_of_mem _ hw), fun he =>
        hn.notMem ((show w = s from he) ▸ hw)⟩
  · rintro ⟨x, hx, l, ⟨hh, ht, hn, hc, ha⟩, rfl⟩
    cases l with
    | nil => simp at hh
    | cons y l =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst y
      refine ⟨rfl, by rw [List.getLast?_cons_cons, ht],
        List.nodup_cons.mpr ⟨fun h => (ha _ h).2 rfl, hn⟩,
        List.isChain_cons_cons.mpr ⟨inside _ hx, hc⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact hs
      · exact (ha _ h).1

variable [Fintype V]

theorem paths_ncard_step (hs : s ∈ S) (hne : s ≠ t) (T : Finset V)
    (inside : ∀ x ∈ T, G.Adj s x)
    (cover : ∀ x ∈ S, G.Adj s x → x ∈ T) :
    (paths G S s t).ncard = ∑ x ∈ T, (paths G (S \ {s}) x t).ncard := by
  classical
  rw [paths_step hs hne T inside cover]
  clear inside cover
  let f (x : V) := List.cons s '' paths G (S \ {s}) x t
  have hf (x : V) : (f x).Finite := (paths_finite _ _ _ _).image _
  change (⋃ x ∈ T, f x).ncard = _
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have dis : Disjoint (f x) (⋃ y ∈ U, f y) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨l, hl, rfl⟩ hu
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hu
      obtain ⟨hyU, h⟩ := Set.mem_iUnion.mp hy
      obtain ⟨k, hk, he⟩ := h
      obtain rfl := List.cons_injective he
      exact hx ((Option.some.inj (hk.1.symm.trans hl.1)) ▸ hyU)
    have fin : (⋃ y ∈ U, f y).Finite := U.finite_toSet.biUnion (fun i _ => hf i)
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq dis (hf x) fin,
      Finset.sum_insert hx, ih, Set.ncard_image_of_injective _ List.cons_injective]

end AdamConjecture
