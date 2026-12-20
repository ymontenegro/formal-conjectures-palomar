/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszPathRemoval.Robust

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

variable {A B : Set V} {x y z : V} {T : Finset V}

theorem support_to_end (P : G.Walk x y) (ha : ∀ w ∈ P.support, w ∈ A)
    (hz : z ∈ P.support) : RIn G A z y := by
  induction P generalizing z with
  | nil =>
    simp at hz
    subst z
    exact RIn.rfl'
  | @cons a b c h p ih =>
    have hp : ∀ w ∈ p.support, w ∈ A := fun w hw => ha w (by simp [hw])
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact (RIn.single (ha _ (by simp)) (hp _ p.start_mem_support) h).trans
        (ih hp p.start_mem_support)
    · exact ih hp hz

theorem support_to_start (P : G.Walk x y) (ha : ∀ w ∈ P.support, w ∈ A)
    (hz : z ∈ P.support) : RIn G A z x :=
  support_to_end P.reverse (by simpa using ha) (by simpa using hz)

/-- Cutting one vertex from a path leaves each surviving vertex connected
to at least one surviving endpoint. -/
theorem support_after_cut (P : G.Walk x y) (hp : P.IsPath)
    (ha : ∀ w ∈ P.support, w ∈ A) (ht : T.card ≤ 1) (hz : z ∈ P.support) (hzt : z ∉ T) :
    (x ∉ T ∧ RIn G (A \ (T : Set V)) z x) ∨ (y ∉ T ∧ RIn G (A \ (T : Set V)) z y) := by
  induction P with
  | nil =>
    simp at hz
    subst z
    exact Or.inl ⟨hzt, RIn.rfl'⟩
  | @cons a b c h p ih =>
    have hb : ∀ w ∈ p.support, w ∈ A := fun w hw => ha w (by simp [hw])
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl ⟨hzt, RIn.rfl'⟩
    by_cases hT : a ∈ T
    · have avoid : ∀ w ∈ p.support, w ∈ A \ (T : Set V) := by
        intro w hw
        refine ⟨hb w hw, fun he => ?_⟩
        have eq := Finset.card_le_one.mp ht w he a hT
        exact ((Walk.cons_isPath_iff h p).mp hp).2 (eq ▸ hw)
      exact Or.inr ⟨(avoid _ p.end_mem_support).2, support_to_end p avoid hz⟩
    rcases ih hp.of_cons hb hz with ⟨hbt, hr⟩ | hh
    · exact Or.inl ⟨hT, hr.tail ⟨hb _ p.start_mem_support, hbt⟩ ⟨ha _ (by simp), hT⟩ h.symm⟩
    · exact Or.inr hh

/-- Join the new vertices back to a surviving vertex of a robust set. -/
theorem Robust.extend (hB : Robust G B) (hBA : B ⊆ A)
    (connect : ∀ T : Finset V, T.card ≤ 1 → ∀ v ∈ A, v ∉ T →
      ∃ w ∈ B, w ∉ T ∧ RIn G (A \ (T : Set V)) v w) : Robust G A := by
  intro T ht a ha haT b hb hbT
  obtain ⟨c, hc, hcT, hr⟩ := connect T ht a ha haT
  obtain ⟨d, hd, hdT, hs⟩ := connect T ht b hb hbT
  have inc : B \ (T : Set V) ⊆ A \ (T : Set V) := fun _ h => ⟨hBA h.1, h.2⟩
  exact hr.trans (((hB T ht c hc hcT d hd hdT).mono inc).trans hs.symm)

/-- An outside path with contacts at two distinct old vertices enlarges a
robust set. The outside path may have just one vertex. -/
theorem Robust.ear (hB : Robust G B) (P : G.Walk x y) (hp : P.IsPath)
    (hout : ∀ w ∈ P.support, w ∉ B) {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hne : a ≠ b) (hax : G.Adj a x) (hyb : G.Adj y b) :
    Robust G (B ∪ {w | w ∈ P.support}) := by
  let U := B ∪ {w | w ∈ P.support}
  apply hB.extend Set.subset_union_left
  intro T ht z hz hzt
  rcases hz with hz | hz
  · exact ⟨z, hz, hzt, RIn.rfl'⟩
  have mem (w) (hw : w ∈ P.support) : w ∈ U := Or.inr hw
  have avoid {v : V} (hv : v ∈ B) (hvT : v ∈ T) :
      ∀ w ∈ P.support, w ∈ U \ (T : Set V) := by
    intro w hw
    refine ⟨mem w hw, fun he => hout w hw ?_⟩
    exact (Finset.card_le_one.mp ht v hvT w he) ▸ hv
  have left (haT : a ∉ T) (hxT : x ∉ T) (hr : RIn G (U \ (T : Set V)) z x) :=
    hr.tail ⟨mem x P.start_mem_support, hxT⟩ ⟨Or.inl ha, haT⟩ hax.symm
  have right (hbT : b ∉ T) (hyT : y ∉ T) (hr : RIn G (U \ (T : Set V)) z y) :=
    hr.tail ⟨mem y P.end_mem_support, hyT⟩ ⟨Or.inl hb, hbT⟩ hyb
  by_cases haT : a ∈ T
  · have ok := avoid ha haT
    have hbT : b ∉ T := fun h => hne (Finset.card_le_one.mp ht a haT b h)
    exact ⟨b, hb, hbT, right hbT (ok _ P.end_mem_support).2 (support_to_end P ok hz)⟩
  by_cases hbT : b ∈ T
  · have ok := avoid hb hbT
    exact ⟨a, ha, haT, left haT (ok _ P.start_mem_support).2 (support_to_start P ok hz)⟩
  rcases support_after_cut P hp mem ht hz hzt with ⟨hv, hr⟩ | ⟨hv, hr⟩
  · exact ⟨a, ha, haT, left haT hv hr⟩
  · exact ⟨b, hb, hbT, right hbT hv hr⟩

end LovaszPathRemoval
