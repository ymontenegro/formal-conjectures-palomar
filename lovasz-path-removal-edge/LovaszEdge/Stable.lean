/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Reach

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

/-- Inside a robust set, deleting fewer than q vertices leaves any two
remaining vertices joined. We impose the lower bound on the size separately. -/
def StableAt (G : SimpleGraph V) (A : Set V) (q : ℕ) : Prop :=
  ∀ T : Finset V, T.card < q → ∀ x ∈ A, x ∉ T → ∀ y ∈ A, y ∉ T →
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

theorem StableAt.isKConnected {q : ℕ} [Fintype A] (h : StableAt G A q) (hc : q < A.ncard) :
    (G.induce A).IsKConnected q := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hc
  refine ⟨hc, fun S hS => ?_⟩
  let T := S.image Subtype.val
  have hT : T.card < q := lt_of_le_of_lt Finset.card_image_le hS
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

end Finite
end LovaszPathRemoval
