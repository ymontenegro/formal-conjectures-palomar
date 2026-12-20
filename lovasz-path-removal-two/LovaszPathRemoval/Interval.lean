/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Best

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

variable {x y : V} {P : G.Walk x y} {C S : Set V} {i j : ℕ}

/-- Reachability along a closed interval of a walk. -/
theorem along (P : G.Walk x y) (hij : i ≤ j) (hj : j ≤ P.length)
    (hs : ∀ t, i ≤ t → t ≤ j → P.getVert t ∈ S) :
    RIn G S (P.getVert i) (P.getVert j) := by
  induction j, hij using Nat.le_induction with
  | base => exact RIn.rfl'
  | succ k hk ih =>
    exact (ih (by omega) (fun t ht h => hs t ht (by omega))).tail
      (hs k hk (by omega)) (hs _ (by omega) (by omega)) (P.adj_getVert_succ (by omega))

/-- The open interval of vertices returned to the remainder by a detour. -/
def middle (P : G.Walk x y) (i j : ℕ) : Set V :=
  {v | ∃ t, i < t ∧ t < j ∧ P.getVert t = v}

theorem middle_on {v : V} (hv : v ∈ middle P i j) : v ∈ P.support := by
  obtain ⟨t, -, -, rfl⟩ := hv
  exact P.getVert_mem_support _

theorem middle_connected (hj : j ≤ P.length) (hs : middle P i j ⊆ S) :
    ∀ u ∈ middle P i j, ∀ v ∈ middle P i j, RIn G S u v := by
  have from_left : ∀ v ∈ middle P i j, RIn G S (P.getVert (i+1)) v := by
    rintro _ ⟨t, hi, ht, rfl⟩
    exact along P hi (by omega) fun k hk hk' => hs ⟨k, hk, by omega, rfl⟩
  exact fun u hu v hv => (from_left u hu).symm.trans (from_left v hv)

/-- Choose the first and last contacts. The empty case uses a degenerate
interval, which will give the same cut argument. -/
theorem extremes (P : G.Walk x y) (C : Set V) :
    ∃ i j, i ≤ j ∧ j ≤ P.length ∧
      (∀ u ∈ C, ∀ t ≤ P.length, G.Adj u (P.getVert t) → i ≤ t ∧ t ≤ j) ∧
      (i < j → (∃ u ∈ C, G.Adj u (P.getVert i)) ∧
        ∃ v ∈ C, G.Adj v (P.getVert j)) := by
  classical
  let F := (Finset.range (P.length + 1)).filter fun t => ∃ u ∈ C, G.Adj u (P.getVert t)
  have mem (t) : t ∈ F ↔ t ≤ P.length ∧ ∃ u ∈ C, G.Adj u (P.getVert t) := by
    simp [F]
  by_cases h : F.Nonempty
  · have hi := F.min'_mem h
    have hj := F.max'_mem h
    refine ⟨F.min' h, F.max' h, F.min'_le _ hj, ((mem _).mp hj).1, ?_, ?_⟩
    · intro u hu t ht ha
      have hf := (mem t).mpr ⟨ht, u, hu, ha⟩
      exact ⟨F.min'_le _ hf, F.le_max' _ hf⟩
    · exact fun _ => ⟨((mem _).mp hi).2, ((mem _).mp hj).2⟩
  · exact ⟨0, 0, le_rfl, Nat.zero_le _, fun u hu t ht ha =>
      (h ⟨t, (mem t).mpr ⟨ht, u, hu, ha⟩⟩).elim, fun hlt => (lt_irrefl _ hlt).elim⟩

/-- Follow the prefix, cross the chosen component and follow the suffix.
A shortest path in this allowed set may skip even more vertices. -/
theorem detour (hp : P.IsPath) (hij : i ≤ j) (hj : j ≤ P.length)
    (hc : ∀ u ∈ C, ∀ v ∈ C, RIn G C u v)
    (ends : i < j → (∃ u ∈ C, G.Adj u (P.getVert i)) ∧
        ∃ v ∈ C, G.Adj v (P.getVert j)) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.toSubgraph.IsInduced ∧
      ∀ w ∈ Q.support, w ∈ C ∨ w ∈ P.support ∧ w ∉ middle P i j := by
  let U : Set V := C ∪ {w | w ∈ P.support ∧ w ∉ middle P i j}
  have mem (t) (ht : t ≤ P.length) (h : t ≤ i ∨ j ≤ t) : P.getVert t ∈ U := by
    refine Or.inr ⟨P.getVert_mem_support _, ?_⟩
    rintro ⟨k, hik, hkj, he⟩
    have := getVert_inj hp (by omega) ht he
    omega
  have hiU := mem i (by omega) (Or.inl le_rfl)
  have hjU := mem j hj (Or.inr le_rfl)
  have first : RIn G U x (P.getVert i) := by
    simpa using along (S := U) P (Nat.zero_le i) (by omega)
      (fun k _ hk => mem k (by omega) (Or.inl hk))
  have last : RIn G U (P.getVert j) y := by
    simpa using along (S := U) P hj le_rfl (fun k hk ht => mem k ht (Or.inr hk))
  have cross : RIn G U (P.getVert i) (P.getVert j) := by
    rcases hij.eq_or_lt with rfl | hlt
    · exact RIn.rfl'
    obtain ⟨⟨u, hu, ha⟩, v, hv, hb⟩ := ends hlt
    have h₁ : RIn G U u v := (hc u hu v hv).mono Set.subset_union_left
    exact ((RIn.single hiU (Or.inl hu) ha.symm).trans h₁).tail (Or.inl hv) hjU hb
  have hx : x ∈ U := by simpa using mem 0 (by omega) (Or.inl (Nat.zero_le _))
  exact exists_induced_path hx (first.trans (cross.trans last))

end LovaszPathRemoval
