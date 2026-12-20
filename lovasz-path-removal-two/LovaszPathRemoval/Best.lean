/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Potential

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

variable {x y : V} {B : Set V} {P : G.Walk x y}

def rest (P : G.Walk x y) (B : Set V) : Set V := {v | v ∉ P.support ∧ v ∉ B}

structure Feasible (P : G.Walk x y) (B : Set V) : Prop where
  path : P.IsPath
  induced : P.toSubgraph.IsInduced
  offPath : ∀ ⦃v⦄, v ∈ B → v ∉ P.support
  size : 2 < B.ncard
  robust : Robust G B

variable [Fintype V]

/-- First maximize the size of the robust set. For that set maximize
the potential of the remaining vertices. -/
structure Best (P : G.Walk x y) (B : Set V) : Prop extends Feasible P B where
  largest : ∀ (Q : G.Walk x y) (D : Set V), Feasible Q D → D.ncard ≤ B.ncard
  greatest : ∀ Q : G.Walk x y, Feasible Q B →
    mass G (rest Q B) (rest Q B) ≤ mass G (rest P B) (rest P B)

theorem mass_bound (G : SimpleGraph V) (A : Set V) :
    mass G A A ≤ Fintype.card V * 2 ^ Fintype.card V := by
  classical
  calc
    _ ≤ ∑ _v ∈ A.toFinset, 2 ^ Fintype.card V := by
      apply Finset.sum_le_sum
      intro v _
      apply Nat.pow_le_pow_right (by decide)
      rw [← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card _
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)

theorem exists_best (hG : G.IsKConnected 5) (x y : V) :
    ∃ (P : G.Walk x y) (B : Set V), Best P B := by
  classical
  obtain ⟨P₀, B₀, hp, hi, hB, hn, hb⟩ := initial_pair hG x y
  let good (n : ℕ) := ∃ (P : G.Walk x y) (B : Set V), Feasible P B ∧ B.ncard = n
  have h₀ : good B₀.ncard := ⟨P₀, B₀, ⟨hp, hi, hB, hn, hb⟩, rfl⟩
  obtain ⟨P, B, hf, he⟩ := Nat.findGreatest_spec (P := good) (Set.ncard_le_card _) h₀
  have maxB (Q : G.Walk x y) (D : Set V) (hq : Feasible Q D) : D.ncard ≤ B.ncard := by
    rw [he]
    exact Nat.le_findGreatest (Set.ncard_le_card D) ⟨Q, D, hq, rfl⟩
  let value (n : ℕ) := ∃ Q : G.Walk x y, Feasible Q B ∧ mass G (rest Q B) (rest Q B) = n
  obtain ⟨Q, hq, hval⟩ := Nat.findGreatest_spec (P := value) (mass_bound G (rest P B))
    ⟨P, hf, rfl⟩
  refine ⟨Q, B, hq, maxB, fun R hR => ?_⟩
  rw [hval]
  exact Nat.le_findGreatest (mass_bound _ _) ⟨R, hR, rfl⟩

theorem Best.best_core (h : Best P B) (Q : G.Walk x y) (hf : Feasible Q B) :
    ∀ (a b : V), a ∈ B → b ∈ B → ∀ (u v : V), u ∈ rest Q B →
      RIn G (rest Q B) u v → G.Adj u a → G.Adj v b → a = b := by
  intro a b ha hb u v hu hr hua hvb
  by_contra hne
  obtain ⟨W, hw, -, hs⟩ := exists_induced_path hu hr
  let D := B ∪ {z | z ∈ W.support}
  have hlt : B.ncard < D.ncard := by
    apply Set.ncard_lt_ncard
    · exact ⟨Set.subset_union_left, fun he => hu.2 (he (Or.inr W.start_mem_support))⟩
    · exact Set.toFinite _
  have hd : Feasible Q D := by
    refine ⟨hf.path, hf.induced, ?_, h.size.trans hlt, ?_⟩
    · rintro w (hwb | hww)
      · exact hf.offPath hwb
      · exact (hs w hww).1
    · exact h.robust.ear W hw (fun w hmem => (hs w hmem).2) ha hb hne hua.symm hvb
  exact (h.largest Q D hd).not_gt hlt

/-- A vertex to delete to cover all contacts with the core.
If there are no contacts, any vertex in the core will do. -/
theorem Best.contact (h : Best P B) {Q : G.Walk x y} (hf : Feasible Q B)
    {S : Set V} (hs : S ⊆ rest Q B)
    (hc : ∀ u ∈ S, ∀ v ∈ S, RIn G (rest Q B) u v) :
    ∃ w ∈ B, ∀ u ∈ S, ∀ b ∈ B, G.Adj u b → b = w := by
  by_cases hex : ∃ v ∈ S, ∃ w ∈ B, G.Adj v w
  · obtain ⟨v, hv, w, hw, ha⟩ := hex
    exact ⟨w, hw, fun u hu b hb hu' =>
      h.best_core Q hf b w hb hw u v (hs hu) (hc u hu v hv) hu' ha⟩
  · obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((by decide : 0 < 2).trans h.size))
    exact ⟨w, hw, fun u hu b hb ha => (hex ⟨u, hu, b, hb, ha⟩).elim⟩

end LovaszPathRemoval
