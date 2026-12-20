/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Reach

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

/-- Inside a robust set, deleting at most one vertex leaves any two
remaining vertices joined. We impose the lower bound on the size separately. -/
def Robust (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ T : Finset V, T.card ≤ 1 → ∀ x ∈ A, x ∉ T → ∀ y ∈ A, y ∉ T →
    RIn G (A \ (T : Set V)) x y

variable {A B : Set V} {x y : V}

theorem RIn.mono (h : RIn G A x y) (hAB : A ⊆ B) : RIn G B x y := by
  induction h with
  | refl => exact RIn.rfl'
  | tail _ step ih => exact ih.tail (hAB step.1) (hAB step.2.1) step.2.2

theorem RIn.induce (S : Finset A) {T : Finset V}
    (h : RIn G (A \ (T : Set V)) x y) (hT : ∀ v ∈ S, v.val ∈ T)
    (hx : x ∈ A) (hy : y ∈ A) :
    RIn (G.induce A) ((S : Set A)ᶜ) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact RIn.rfl'
  | tail _ hbc ih =>
    exact (ih hbc.1.1).tail (fun hm => hbc.1.2 (hT _ hm))
      (fun hm => hbc.2.1.2 (hT _ hm)) hbc.2.2

section Finite

variable [Fintype V]

omit [Fintype V] in

theorem Robust.isKConnected [Fintype A] (h : Robust G A) (hc : 2 < A.ncard) :
    (G.induce A).IsKConnected 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hc
  refine ⟨hc, fun S hS => ?_⟩
  let T := S.image Subtype.val
  have hT : T.card ≤ 1 := Finset.card_image_le.trans (by omega)
  have out (v : A) (hv : v ∉ S) : v.val ∉ T := by
    intro he
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp he
    exact hv (Subtype.ext he ▸ hw)
  apply connected_of_rIn
  · by_contra hn
    have hall : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v =>
      Classical.byContradiction fun hv => hn ⟨v, hv⟩
    rw [hall, Finset.card_univ] at hS
    omega
  · intro a ha b hb
    exact (h T hT a.val a.property (out a ha) b.val b.property (out b hb)).induce S
      (fun v hv => Finset.mem_image.mpr ⟨v, hv, rfl⟩) a.property b.property

theorem two_connected_of_small_compl [Fintype A] (hG : G.IsKConnected 5)
    (hsmall : Aᶜ.ncard ≤ 2) : (G.induce A).IsKConnected 2 := by
  classical
  have hcard := Set.ncard_compl_add_ncard A
  rw [Nat.card_eq_fintype_card] at hcard
  have hn := hG.1
  refine Robust.isKConnected ?_ (by omega)
  intro T ht u hu huT v hv hvT
  let X := Aᶜ.toFinset ∪ T
  have hx : X.card < 5 := by
    have h := Finset.card_union_le Aᶜ.toFinset T
    rw [Set.ncard_eq_toFinset_card'] at hsmall
    unfold X
    omega
  have hr := isKConnected_rIn hG hx (u := u) (v := v)
    (by simp [X, hu, huT]) (by simp [X, hv, hvT])
  exact hr.mono (by intro z; simp [X])

/-- Handles coincident and adjacent endpoints, including deletion of the endpoints. -/
theorem two_short [DecidableEq V] (hG : G.IsKConnected 5) (h : x = y ∨ G.Adj x y) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.induce {v | v ∉ P.support}) 2 := by
  classical
  let S : Finset V := {x, y}
  have hx : x ∈ (S : Set V) := by simp [S]
  have hr : RIn G (S : Set V) x y := by
    rcases h with rfl | ha
    · exact RIn.rfl'
    · exact RIn.single hx (by simp [S]) ha
  obtain ⟨P, hp, hi, hs⟩ := exists_induced_path hx hr
  refine ⟨P, hp, hi, two_connected_of_small_compl hG ?_⟩
  apply le_trans (Set.ncard_le_ncard (t := (S : Set V)) ?_)
  · rw [Set.ncard_coe_finset]
    exact (Finset.card_insert_le _ _).trans (by simp)
  · intro z hz
    exact hs z (by simpa using hz)

end Finite
end LovaszPathRemoval
