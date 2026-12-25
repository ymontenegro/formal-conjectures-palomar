/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ThomassePaths.Forest
import Mathlib.Tactic

/-!
# From forests to partitions into paths
-/

@[expose] public section

namespace Thomasse
open Relation Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V}

/-- `L` partitions `S` into nonempty directed paths. -/
structure IsPathPartition (D : Digraph V) (S : Finset V) (L : List (List V)) : Prop where
  ne : ∀ l ∈ L, l ≠ []
  chain : ∀ l ∈ L, l.IsChain D.Adj
  nodup : L.flatten.Nodup
  mem : ∀ v, v ∈ L.flatten ↔ v ∈ S

omit [DecidableEq V] in
lemma IsPathPartition.perm {S : Finset V} {L L' : List (List V)} (H : IsPathPartition D S L)
    (hp : L.Perm L') : IsPathPartition D S L' where
  ne l hl := H.ne l (hp.mem_iff.2 hl)
  chain l hl := H.chain l (hp.mem_iff.2 hl)
  nodup := hp.flatten.nodup_iff.1 H.nodup
  mem v := by rw [← hp.flatten.mem_iff, H.mem]

/-- The vertices of a forest can be partitioned into paths that end at leaves. -/
theorem IsForest.exists_paths {p : V → V} {h : V → ℕ} (S : Finset V) (F : IsForest D S p h) :
    ∃ L, IsPathPartition D S L ∧ ∀ l ∈ L, ∀ x ∈ l.getLast?, x ∈ leaves S p := by
  induction hn : S.card generalizing S with
  | zero =>
    rw [card_eq_zero] at hn
    subst hn
    exact ⟨[], ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨y, hyS, hymax⟩ := exists_max_image S h (card_pos.1 (by omega))
    have hy : y ∈ leaves S p := mem_leaves.2 ⟨hyS, fun w hw e => by
      by_contra hwy
      have := (F.step w hw (fun e' => hwy (e'.symm.trans e))).2
      have := hymax w hw
      rw [e] at *
      omega⟩
    obtain ⟨L, HL, hlast⟩ := ih (S.erase y) (F.erase hy) (by rw [card_erase_of_mem hyS, hn]; rfl)
    have hyL : y ∉ L.flatten := fun hh => by simpa using (HL.mem y).1 hh
    -- a leaf of `S \ y` other than the parent of `y` is a leaf of `S`
    have hup : ∀ x ∈ leaves (S.erase y) p, p y ≠ x → x ∈ leaves S p := by
      intro x hx hpx
      rw [mem_leaves] at hx ⊢
      refine ⟨mem_of_mem_erase hx.1, fun w hw e => ?_⟩
      exact hx.2 w (mem_erase.2 ⟨fun e' => hpx (e' ▸ e), hw⟩) e
    by_cases hex : p y ≠ y ∧ ∃ l ∈ L, p y ∈ l.getLast?
    · obtain ⟨hpy, l, hl, hpl⟩ := hex
      have hperm := List.perm_cons_erase hl
      have H' := HL.perm hperm
      have hnd := H'.nodup
      rw [List.flatten_cons, List.nodup_append] at hnd
      have hyl : y ∉ l ++ (L.erase l).flatten := by
        rw [← List.flatten_cons, ← hperm.flatten.mem_iff]; exact hyL
      rw [List.mem_append, not_or] at hyl
      refine ⟨(l ++ [y]) :: L.erase l, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro l' hl'
        rcases List.mem_cons.1 hl' with rfl | hl'
        · simp
        · exact H'.ne l' (List.mem_cons_of_mem _ hl')
      · intro l' hl'
        rcases List.mem_cons.1 hl' with rfl | hl'
        · refine List.isChain_append.2 ⟨HL.chain l hl, by simp, ?_⟩
          intro x hx z hz
          rw [Option.mem_def] at hx hpl
          rw [hpl] at hx
          simp at hx hz
          rw [← hx, ← hz]
          exact (F.step y hyS hpy).1
        · exact H'.chain l' (List.mem_cons_of_mem _ hl')
      · have hq : ((l ++ [y]) :: L.erase l).flatten.Perm (y :: (l ++ (L.erase l).flatten)) := by
          simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
          exact List.perm_middle
        rw [hq.nodup_iff, List.nodup_cons, List.mem_append, not_or]
        exact ⟨hyl, by simpa using H'.nodup⟩
      · intro v
        have := H'.mem v
        rw [List.flatten_cons, List.mem_append, mem_erase] at this
        simp only [List.flatten_cons, List.mem_append, List.mem_singleton]
        rcases eq_or_ne v y with rfl | hvy
        · simp [hyS]
        · rw [or_iff_left hvy, this, and_iff_right hvy]
      · intro l' hl' x hx
        rcases List.mem_cons.1 hl' with rfl | hl'
        · simp at hx
          exact hx ▸ hy
        · refine hup x (hlast l' (List.mem_of_mem_erase hl') x hx) ?_
          rintro rfl
          exact hnd.2.2 _ (List.mem_of_getLast? hpl) _
            (List.mem_flatten.2 ⟨l', hl', List.mem_of_getLast? hx⟩) rfl
    · refine ⟨[y] :: L, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · simp
        · exact HL.ne l hl
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · simp
        · exact HL.chain l hl
      · simpa using ⟨by simpa using hyL, HL.nodup⟩
      · intro v
        have := HL.mem v
        rw [mem_erase] at this
        rw [List.flatten_cons, List.mem_append, this, List.mem_singleton]
        rcases eq_or_ne v y with rfl | hvy
        · simp [hyS]
        · simp [hvy]
      · intro l hl x hx
        rcases List.mem_cons.1 hl with rfl | hl
        · simp at hx
          exact hx ▸ hy
        · have hx' := hlast l hl x hx
          refine hup x hx' ?_
          rintro rfl
          exact hex ⟨(mem_erase.1 (mem_leaves.1 hx').1).1, l, hl, hx⟩

/-- There are at most `|T|` disjoint nonempty paths with last vertices in `T`. -/
lemma length_le_of_last (L : List (List V)) (T : Finset V) (hne : ∀ l ∈ L, l ≠ [])
    (hnd : L.flatten.Nodup) (hT : ∀ l ∈ L, ∀ x ∈ l.getLast?, x ∈ T) : L.length ≤ T.card := by
  induction L generalizing T with
  | nil => simp
  | cons l L ih =>
    have hl := hne l (by simp)
    have hx : l.getLast hl ∈ l.getLast? := by simp [List.getLast?_eq_some_getLast hl]
    have hxT := hT l (by simp) _ hx
    rw [List.flatten_cons, List.nodup_append] at hnd
    have := ih (T.erase (l.getLast hl)) (fun l' h => hne l' (List.mem_cons_of_mem _ h)) hnd.2.1
      (fun l' h x hx' => mem_erase.2 ⟨fun e => hnd.2.2 _ (List.getLast_mem hl) x
        (List.mem_flatten.2 ⟨l', h, List.mem_of_getLast? hx'⟩) e.symm,
        hT l' (List.mem_cons_of_mem _ h) x hx'⟩)
    rw [card_erase_of_mem hxT] at this
    have := card_pos.2 ⟨_, hxT⟩
    simp only [List.length_cons]
    omega

/-- A partition into paths can be refined to any larger number of paths up to `|S|`. -/
lemma IsPathPartition.refine {S : Finset V} {L : List (List V)} (H : IsPathPartition D S L)
    {m : ℕ} (h1 : L.length ≤ m) (h2 : m ≤ S.card) :
    ∃ L', IsPathPartition D S L' ∧ L'.length = m := by
  induction m, h1 using Nat.le_induction with
  | base => exact ⟨L, H, rfl⟩
  | succ m _ ih =>
    obtain ⟨L, H, hL⟩ := ih (by omega)
    have hcard : L.flatten.length = S.card := by
      rw [← List.toFinset_card_of_nodup H.nodup]
      congr 1; ext v; simpa using H.mem v
    obtain ⟨l, hl, hl2⟩ : ∃ l ∈ L, 2 ≤ l.length := by
      by_contra hcon
      push Not at hcon
      have : (L.map List.length).sum ≤ (L.map List.length).length • 1 :=
        List.sum_le_length_nsmul _ _ (by
          intro x hx
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
          have := hcon l hl
          omega)
      rw [← List.length_flatten] at this
      simp at this
      rw [List.length_flatten] at hcard
      omega
    have hperm := List.perm_cons_erase hl
    have H' := H.perm hperm
    match l, hl2 with
    | x :: y :: t, _ =>
      refine ⟨[x] :: (y :: t) :: L.erase (x :: y :: t), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro l' hl'
        simp only [List.mem_cons] at hl'
        rcases hl' with rfl | rfl | hl'
        · simp
        · simp
        · exact H'.ne l' (List.mem_cons_of_mem _ hl')
      · intro l' hl'
        simp only [List.mem_cons] at hl'
        rcases hl' with rfl | rfl | hl'
        · simp
        · exact (List.isChain_cons.1 (H.chain _ hl)).2
        · exact H'.chain l' (List.mem_cons_of_mem _ hl')
      · simpa using H'.nodup
      · intro v
        rw [← H'.mem v]; simp
      · have := hperm.length_eq
        simp only [List.length_cons] at this ⊢
        omega

end Thomasse
