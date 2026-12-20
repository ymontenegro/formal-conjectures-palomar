/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Stable
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A truncated count of edges entering a vertex set -/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {q : ℕ} {U : Set V}

def nbr (G : SimpleGraph V) (U : Set V) (v : V) := {u ∈ U | G.Adj v u}

noncomputable def charge (G : SimpleGraph V) (q : ℕ) (U : Set V) (v : V) : ℕ :=
  if v ∈ U then 0 else min q (nbr G U v).ncard

def hull (G : SimpleGraph V) (q : ℕ) (U : Set V) : Set V :=
  U ∪ {v | q ≤ (nbr G U v).ncard}

def boundary (G : SimpleGraph V) (A : Set V) : Set V :=
  {v ∈ A | ∃ w, w ∉ A ∧ G.Adj v w}

theorem charge_le (v : V) : charge G q U v ≤ q := by
  unfold charge
  split
  · exact Nat.zero_le _
  · exact min_le_left _ _

theorem charge_zero {v : V} (h : ∀ u ∈ U, ¬G.Adj v u) : charge G q U v = 0 := by
  have he : nbr G U v = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => h _ hu.1 hu.2
  simp [charge, he]

variable [Fintype V]

noncomputable def weight (G : SimpleGraph V) (q : ℕ) (U : Set V) : ℕ :=
  ∑ v, charge G q U v

/-- A vertex outside the hull pays for all its edges into the two disjoint parts. -/
theorem light {L R : Set V} (hl : L ⊆ U) (hr : R ⊆ U) (hd : Disjoint L R)
    {v : V} (hv : v ∉ hull G q U) : charge G q L v + charge G q R v ≤ charge G q U v := by
  have ho : v ∉ U := fun h => hv (.inl h)
  have hs : (nbr G U v).ncard < q := Nat.lt_of_not_ge fun h => hv (.inr h)
  have hdis : Disjoint (nbr G L v) (nbr G R v) :=
    Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha.1 hb.1
  have hsub : nbr G L v ∪ nbr G R v ⊆ nbr G U v := by
    rintro _ (h | h)
    · exact ⟨hl h.1, h.2⟩
    · exact ⟨hr h.1, h.2⟩
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdis] at hcard
  simp only [charge, ite_eq_right ho, ite_eq_right (mt (@hl v) ho), ite_eq_right (mt (@hr v) ho)]
  omega

theorem split_charge (T : Finset V) (a v : V)
    (L R : Set V)
    (hl : ∀ x, x ∈ L ↔ x ∈ U ∧ x ∉ T ∧ RIn G (hull G q U \ (T : Set V)) a x)
    (hr : ∀ x, x ∈ R ↔ x ∈ U ∧ x ∉ T ∧ ¬RIn G (hull G q U \ (T : Set V)) a x) :
    charge G q L v + charge G q R v ≤ charge G q U v + if v ∈ T then 2 * q else 0 := by
  by_cases ht : v ∈ T
  · rw [ite_eq_left ht]
    have h1 := charge_le (G := G) (q := q) (U := L) v
    have h2 := charge_le (G := G) (q := q) (U := R) v
    omega
  rw [ite_eq_right ht, add_zero]
  by_cases hv : v ∈ hull G q U
  · have hm : v ∈ hull G q U \ (T : Set V) := ⟨hv, ht⟩
    by_cases ha : RIn G (hull G q U \ (T : Set V)) a v
    · have hz : charge G q R v = 0 := by
        apply charge_zero
        intro w hw he
        obtain ⟨hu, hw', hn⟩ := (hr w).mp hw
        exact hn (ha.tail hm ⟨.inl hu, hw'⟩ he)
      rw [hz, add_zero]
      by_cases hu : v ∈ U
      · simp [charge, (hl v).mpr ⟨hu, ht, ha⟩, hu]
      · have hq : q ≤ (nbr G U v).ncard := hv.resolve_left hu
        exact (charge_le v).trans (by simp [charge, hu, hq])
    · have hz : charge G q L v = 0 := by
        apply charge_zero
        intro w hw he
        obtain ⟨hu, hw', hn⟩ := (hl w).mp hw
        exact ha (hn.tail ⟨.inl hu, hw'⟩ hm he.symm)
      rw [hz, zero_add]
      by_cases hu : v ∈ U
      · simp [charge, (hr v).mpr ⟨hu, ht, ha⟩, hu]
      · have hq : q ≤ (nbr G U v).ncard := hv.resolve_left hu
        exact (charge_le v).trans (by simp [charge, hu, hq])
  · apply light (fun x hx => ((hl x).mp hx).1) (fun x hx => ((hr x).mp hx).1) _ hv
    exact Set.disjoint_left.mpr fun w hw hw' => ((hr w).mp hw').2.2 (((hl w).mp hw).2.2)

theorem split_weight (T : Finset V) (a : V)
    (L R : Set V)
    (hl : ∀ x, x ∈ L ↔ x ∈ U ∧ x ∉ T ∧ RIn G (hull G q U \ (T : Set V)) a x)
    (hr : ∀ x, x ∈ R ↔ x ∈ U ∧ x ∉ T ∧ ¬RIn G (hull G q U \ (T : Set V)) a x) :
    weight G q L + weight G q R ≤ weight G q U + T.card * (2 * q) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => split_charge T a v L R hl hr)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at h
  have he : Finset.univ.filter (fun v => v ∈ T) = T := by ext; simp
  rw [he, Finset.sum_const, smul_eq_mul] at h
  exact h

end LovaszPathRemoval.Edge
