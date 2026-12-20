/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Rank
public import LovaszEdge.Bounds

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {H G : SimpleGraph V} {S : Set V} {k m : ℕ}

noncomputable def score (H : SimpleGraph V) (S : Set V) (k : ℕ) : ℕ :=
  ∑ v, (Fintype.card V + 1) ^ rank H S k v

theorem score_bound :
    score H S k ≤ Fintype.card V * (Fintype.card V + 1) ^ k := by
  let B := Fintype.card V + 1
  have h (v : V) : B ^ rank H S k v ≤ B ^ k := Nat.pow_le_pow_right (by unfold B; omega) rank_le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  exact hs

/-- One improvement over the minimum pays for the entire old bottom layer. -/
theorem score_gain {v : V} (hv : rank H S k v = m) (hm : m < rank G S k v)
    (high : ∀ u, m < rank H S k u → rank H S k u ≤ rank G S k u) :
    score H S k < score G S k := by
  let B := Fintype.card V + 1
  have hb : 0 < B := Nat.succ_pos _
  have h (u : V) : B ^ rank H S k u + (if u = v then B ^ (m+1) else 0) ≤
      B ^ rank G S k u + B ^ m := by
    by_cases he : u = v
    · subst u
      rw [ite_eq_left rfl, hv, add_comm]
      exact Nat.add_le_add_right (Nat.pow_le_pow_right hb hm) _
    rw [ite_eq_right he, add_zero]
    rcases le_or_gt (rank H S k u) m with hl | hh
    · exact le_add_left (Nat.pow_le_pow_right hb hl)
    · exact le_add_right (Nat.pow_le_pow_right hb (high u hh))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hs
  have hx : Fintype.card V * B ^ m < B ^ (m+1) := by
    rw [pow_succ, mul_comm (B ^ m)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hb)
  unfold score
  unfold B at *
  omega

variable {x y : V} {P : G.Walk x y}

structure Candidate (P : G.Walk x y) (S : Set V) (k : ℕ) : Prop where
  path : P.IsPath
  induced : P.toSubgraph.IsInduced
  size : 2 * k < S.ncard
  stable : StableAt (G.deleteEdges P.edgeSet) S k

structure Best (P : G.Walk x y) (S : Set V) (k : ℕ) : Prop extends Candidate P S k where
  maximal : ∀ Q : G.Walk x y, Candidate Q S k →
    score (G.deleteEdges Q.edgeSet) S k ≤ score (G.deleteEdges P.edgeSet) S k

theorem choose_best (hg : G.IsKConnected (threshold k)) (hk : 0 < k) (x y : V) :
    ∃ (P : G.Walk x y) (S : Set V), Best P S k := by
  have hm := (room_core hk).2
  obtain ⟨P, hp, hi⟩ := any_path hg (by omega) x y
  obtain ⟨S, hs, hc⟩ := initial_core hg hp (by omega) hm
  have hd := square_le (k := 2 * k) (by omega)
  have hcand : Candidate P S k :=
    ⟨hp, hi, by omega, stable_of_induce (smaller hc (by omega))⟩
  let value (n : ℕ) := ∃ Q : G.Walk x y, Candidate Q S k ∧ score (G.deleteEdges Q.edgeSet) S k = n
  obtain ⟨Q, hq, he⟩ := Nat.findGreatest_spec (P := value)
    (score_bound (H := G.deleteEdges P.edgeSet) (S := S) (k := k)) ⟨P, hcand, rfl⟩
  refine ⟨Q, S, hq, fun R hR => ?_⟩
  rw [he]
  exact Nat.le_findGreatest score_bound ⟨R, hR, rfl⟩

theorem Candidate.done (hp : Candidate P S k)
    (h : ∀ v, k ≤ rank (G.deleteEdges P.edgeSet) S k v) :
    (G.deleteEdges P.edgeSet).IsKConnected k := by
  have hs := hp.size.trans_le (Set.ncard_le_card S)
  rw [Nat.card_eq_fintype_card] at hs
  exact full_rank_connected (by omega) hp.stable h

theorem Best.no_gain (hp : Best P S k) {v : V} {Q : G.Walk x y} (hq : Candidate Q S k)
    (hv : rank (G.deleteEdges P.edgeSet) S k v = m)
    (high : ∀ u, m < rank (G.deleteEdges P.edgeSet) S k u →
      rank (G.deleteEdges P.edgeSet) S k u ≤ rank (G.deleteEdges Q.edgeSet) S k u) :
    rank (G.deleteEdges Q.edgeSet) S k v ≤ m :=
  le_of_not_gt fun hm => (hp.maximal _ hq).not_gt (score_gain hv hm high)

end LovaszPathRemoval.Edge
