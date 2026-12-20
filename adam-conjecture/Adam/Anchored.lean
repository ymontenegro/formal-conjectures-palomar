/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Cancellation
public import Mathlib.Data.Set.Finite.List

/-!
# Cutting a directed cycle at a vertex

Fix the successor `s` and predecessor `t` of a vertex `v`. Cutting out `v`
leaves a simple path from `s` to `t` avoiding `v`. The path may consist of a
single vertex. In the reverse direction, prepend `v` and take the cyclic
permutation associated to the resulting list.
-/

@[expose] public section

namespace AdamConjecture

open Equiv

variable {V : Type*} {G : Digraph V} {v s t : V}

/-- Lists of vertices of simple directed paths in `S`, including both endpoints. -/
def paths (G : Digraph V) (S : Set V) (s t : V) : Set (List V) :=
  {l | l.head? = some s ∧ l.getLast? = some t ∧ l.Nodup ∧
    l.IsChain G.Adj ∧ ∀ x ∈ l, x ∈ S}

theorem paths_finite [Fintype V] (G : Digraph V) (S : Set V) (s t : V) :
    (paths G S s t).Finite := by
  apply (List.finite_length_le V (Fintype.card V)).subset
  exact fun l hl => hl.2.2.1.length_le_card

variable [DecidableEq V]

/-- The arc condition for a cyclic permutation amounts to the consecutive edges
of the list and its closing edge. -/
theorem formPerm_arcs (G : Digraph V) (l : List V) (hn : l.Nodup)
    (hl : 2 ≤ l.length) :
    (∀ x, l.formPerm x ≠ x → G.Adj x (l.formPerm x)) ↔
      l.IsChain G.Adj ∧ G.Adj (l.getLast (by grind)) (l[0]'(by omega)) := by
  constructor
  · intro ha
    have step (i : ℕ) (hi : i < l.length) : G.Adj l[i] (l.formPerm l[i]) :=
      ha _ ((l.formPerm_apply_mem_ne_self_iff hn _ (List.getElem_mem hi)).mpr hl)
    refine ⟨List.isChain_iff_getElem.mpr (fun i hi => ?_), ?_⟩
    · rw [← l.formPerm_apply_lt_getElem hn i hi]
      exact step i (by omega)
    · cases l with
      | nil => simp at hl
      | cons a r =>
        have := ha _ (((a :: r).formPerm_apply_mem_ne_self_iff hn _
          (List.getLast_mem (by simp))).mpr hl)
        rw [List.formPerm_apply_getLast] at this
        exact this
  · rintro ⟨chain, close⟩ x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_formPerm_apply_ne hx)
    by_cases h : i + 1 < l.length
    · rw [l.formPerm_apply_lt_getElem hn i h]
      exact List.isChain_iff_getElem.mp chain i h
    · have he : l[i] = l.getLast (by grind) := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [he]
      cases l with
      | nil => simp at hl
      | cons a r =>
        rw [List.formPerm_apply_getLast]
        exact close

variable [Fintype V]

theorem anchored_list {σ : Perm V} (hvs : v ≠ s) (h : σ ∈ anchored G v s t) :
    ∃ l ∈ paths G {v}ᶜ s t, σ.toList v = v :: l ∧ (v :: l).formPerm = σ := by
  obtain ⟨⟨hcy, harcs⟩, hs, ht⟩ := h
  have hm : σ v ≠ v := hs ▸ hvs.symm
  have hmem := Perm.mem_supportFinset_iff.mpr hm
  have len := Perm.two_le_length_toList_iff_mem_supportFinset.mpr hmem
  have hn := σ.nodup_toList v
  have hf : (σ.toList v).formPerm = σ :=
    (σ.formPerm_toList v).trans (hcy.cycleOf_eq hm)
  have h0 : (σ.toList v)[0]? = some v := by
    rw [List.getElem?_eq_getElem (by omega), σ.toList_getElem_zero v hmem]
  obtain ⟨l, he⟩ : ∃ l, σ.toList v = v :: s :: l := by
    generalize hq : σ.toList v = q at len hn hf h0
    match q with
    | [] => simp at len
    | [a] => simp at len
    | a :: b :: l =>
      change some a = some v at h0
      replace h0 := Option.some.inj h0
      subst a
      have hb := List.formPerm_apply_head v b l hn
      rw [hf, hs] at hb
      exact ⟨l, by rw [hb]⟩
  rw [he] at hn hf len
  refine ⟨s :: l, ?_, he, hf⟩
  have hchain := ((formPerm_arcs G _ hn len).mp (by rw [hf]; exact harcs)).1
  have hend := (List.formPerm_eq_head_iff_eq_getLast (s :: l) t v).mp (by rw [hf, ht])
  rw [List.getLast_cons (by simp : s :: l ≠ [])] at hend
  refine ⟨rfl, ?_, hn.of_cons, (List.isChain_cons_cons.mp hchain).2, ?_⟩
  · rw [List.getLast?_eq_some_getLast (by simp), hend]
  · intro x hx h
    change x = v at h
    exact hn.notMem (h ▸ hx)

theorem path_anchored (hs : G.Adj v s) (ht : G.Adj t v)
    {l : List V} (h : l ∈ paths G {v}ᶜ s t) :
    (v :: l).formPerm ∈ anchored G v s t ∧ (v :: l).formPerm.toList v = v :: l := by
  obtain ⟨hhead, hlast, hn, hc, hv⟩ := h
  have hnv : v ∉ l := fun h => hv v h rfl
  have nod := List.nodup_cons.mpr ⟨hnv, hn⟩
  cases l with
  | nil => simp at hhead
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    rw [List.getLast?_eq_some_getLast (by simp), Option.some.injEq] at hlast
    have len : 2 ≤ (v :: s :: l).length := by simp
    have last : (v :: s :: l).getLast (by simp) = t :=
      (List.getLast_cons (by simp : s :: l ≠ [])).trans hlast
    refine ⟨⟨⟨List.isCycle_formPerm nod len, (formPerm_arcs G _ nod len).mpr ?_⟩,
      List.formPerm_apply_head _ _ _ nod,
      (List.formPerm_eq_head_iff_eq_getLast _ _ _).mpr last.symm⟩, ?_⟩
    · exact ⟨List.isChain_cons_cons.mpr ⟨hs, hc⟩, by rw [last]; exact ht⟩
    · exact Perm.toList_formPerm_nontrivial _ len nod

/-- Cutting at `v` gives exactly one simple path for each anchored cycle. -/
theorem anchored_ncard (hvs : v ≠ s) (hs : G.Adj v s) (ht : G.Adj t v) :
    (anchored G v s t).ncard = (paths G {v}ᶜ s t).ncard := by
  symm
  refine Set.ncard_congr (fun l _ => (v :: l).formPerm)
    (fun l h => (path_anchored hs ht h).1) ?_ ?_
  · intro a b ha hb he
    have eq := congrArg (fun σ : Perm V => σ.toList v) he
    change (v :: a).formPerm.toList v = (v :: b).formPerm.toList v at eq
    rw [(path_anchored hs ht ha).2, (path_anchored hs ht hb).2] at eq
    exact (List.cons.inj eq).2
  · intro σ h
    obtain ⟨l, hl, -, hf⟩ := anchored_list hvs h
    exact ⟨l, hl, hf⟩

end AdamConjecture
