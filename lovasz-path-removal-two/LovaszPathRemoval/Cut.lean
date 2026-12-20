/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Interval

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

variable [Fintype V] {x y : V} {B C : Set V} {P : G.Walk x y} {i j : ℕ}

/-- The end contacts and up to two vertices of the core separate the
component and the open interval from at least one remaining core vertex. -/
theorem impossible_cut (hG : G.IsKConnected 5) (hp : Feasible P B)
    (hC : C.Nonempty) (hsub : C ⊆ rest P B)
    (hj : j ≤ P.length)
    (bounds : ∀ u ∈ C, ∀ t ≤ P.length, G.Adj u (P.getVert t) → i ≤ t ∧ t ≤ j)
    {w z : V} (hw : w ∈ B) (hz : z ∈ B)
    (contactC : ∀ u ∈ C, ∀ v, v ∉ P.support → G.Adj u v → v ∈ C ∨ v = w)
    (contactM : ∀ u ∈ middle P i j, ∀ v, v ∉ P.support → G.Adj u v → v ∈ C ∨ v = z) :
    False := by
  classical
  let T : Finset V := {P.getVert i, P.getVert j, w, z}
  have ht : T.card < 5 := lt_of_le_of_lt Finset.card_le_four (by decide)
  have hex : ∃ b ∈ B, b ≠ w ∧ b ≠ z := by
    by_contra h
    have hsmall : B ⊆ ({w, z} : Set V) := by
      intro a ha
      by_cases he : a = w
      · exact Or.inl he
      · exact Or.inr (Classical.byContradiction fun he' => h ⟨a, ha, he, he'⟩)
    have hcard := Set.ncard_le_ncard hsmall
    have hpair := Set.ncard_insert_le w ({z} : Set V)
    rw [Set.ncard_singleton] at hpair
    exact hp.size.not_ge (hcard.trans hpair)
  obtain ⟨b, hb, hbw, hbz⟩ := hex
  obtain ⟨c, hc⟩ := hC
  have out (v : V) (hv : v ∉ P.support) (hvw : v ≠ w) (hvz : v ≠ z) : v ∉ T := by
    have hi : v ≠ P.getVert i := fun he => hv (he.symm ▸ P.getVert_mem_support _)
    have hj' : v ≠ P.getVert j := fun he => hv (he.symm ▸ P.getVert_mem_support _)
    simp [T, hi, hj', hvw, hvz]
  have hbT := out b (hp.offPath hb) hbw hbz
  have hcT := out c (hsub hc).1 (fun h => (hsub hc).2 (h.symm ▸ hw))
    (fun h => (hsub hc).2 (h.symm ▸ hz))
  let U := C ∪ middle P i j
  have close : ∀ a ∈ U, ∀ v, a ∈ (↑T : Set V)ᶜ → v ∈ (↑T : Set V)ᶜ → G.Adj a v → v ∈ U := by
    intro a ha v _ hv haV
    have hn : v ≠ P.getVert i ∧ v ≠ P.getVert j ∧ v ≠ w ∧ v ≠ z := by
      simpa [T] using hv
    by_cases hP : v ∈ P.support
    · obtain ⟨t, rfl, ht'⟩ := Walk.mem_support_iff_exists_getVert.mp hP
      have hti : t ≠ i := fun he => hn.1 (congrArg P.getVert he)
      have htj : t ≠ j := fun he => hn.2.1 (congrArg P.getVert he)
      have hbound : i ≤ t ∧ t ≤ j := by
        rcases ha with ha | ⟨k, hik, hkj, rfl⟩
        · exact bounds a ha t ht' haV
        · have := adj_getVert_index hp.path hp.induced (by omega) ht' haV
          omega
      exact Or.inr ⟨t, by omega, by omega, rfl⟩
    · left
      rcases ha with ha | ha
      · exact (contactC a ha v hP haV).resolve_right hn.2.2.1
      · exact (contactM a ha v hP haV).resolve_right hn.2.2.2
  have hreach := isKConnected_rIn hG ht hcT hbT
  rcases RIn.closed U close (Or.inl hc) hreach with he | he
  · exact (hsub he).2 hb
  · exact hp.offPath hb (middle_on he)

end LovaszPathRemoval
