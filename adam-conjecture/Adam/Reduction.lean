/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Recurrence
public import Adam.Numbers

@[expose] public section

namespace AdamConjecture.Example

/-- The reversal of the representative arc. -/
def changed := reverseArc graph (L 0) (R 0 0)

theorem lost_split :
    through graph (L 0) (R 0 0) =
      anchored graph (R 0 0) (L 5) (L 0) ∪ anchored graph (R 0 0) (L 6) (L 0) := by
  ext σ
  constructor
  · rintro ⟨hc, he⟩
    have hn : σ (R 0 0) ≠ R 0 0 := fun h =>
      (show R 0 0 ≠ L 0 by decide) (σ.injective (h.trans he.symm))
    have ha := hc.2 _ hn
    have hs : σ (R 0 0) = L 5 ∨ σ (R 0 0) = L 6 := by
      generalize σ (R 0 0) = z at ha ⊢
      cases z with
      | inl x =>
        change x = 0 + 5 ∨ x = 0 + 6 at ha
        simpa [L] using ha
      | inr p => exact False.elim ha
    exact hs.imp (fun h => ⟨hc, h, he⟩) (fun h => ⟨hc, h, he⟩)
  · rintro (⟨hc, -, he⟩ | ⟨hc, -, he⟩) <;> exact ⟨hc, he⟩

theorem gained_eq :
    through changed (R 0 0) (L 0) = anchored changed (R 0 0) (L 0) (L 1) := by
  ext σ
  constructor
  · rintro ⟨hc, he⟩
    obtain ⟨z, hz⟩ := σ.surjective (R 0 0)
    have hn : σ z ≠ z := by
      intro h
      have heq := h.symm.trans hz
      subst z
      exact (show L 0 ≠ R 0 0 by decide) (he.symm.trans hz)
    have ha := hc.2 z hn
    rw [hz] at ha
    have hp : z = L 1 := by
      rcases ha with ⟨hg, hne⟩ | ⟨-, h⟩
      · rcases z with x | ⟨k, l⟩
        · rcases (adj_LR x 0 0).mp hg with h | h
          · exact (hne ⟨congrArg L h, rfl⟩).elim
          · exact congrArg L h
        · exact False.elim hg
      · exact False.elim (Sum.inr_ne_inl h)
    exact ⟨hc, he, hp ▸ hz⟩
  · exact fun h => ⟨h.1, h.2.1⟩

theorem unchanged_paths :
    paths changed {R 0 0}ᶜ (L 0) (L 1) = paths graph {R 0 0}ᶜ (L 0) (L 1) := by
  apply paths_congr
  intro x hx y hy
  change x ≠ R 0 0 at hx
  change y ≠ R 0 0 at hy
  simp [changed, reverseArc, hx, hy]

theorem lost : (through graph (L 0) (R 0 0)).ncard = 310419318 := by
  have hd : Disjoint (anchored graph (R 0 0) (L 5) (L 0))
      (anchored graph (R 0 0) (L 6) (L 0)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ =>
      (show L 5 ≠ L 6 by decide) (h₁.2.1.symm.trans h₂.2.1)
  rw [lost_split, Set.ncard_union_eq hd,
    anchored_ncard (by decide) (by simp) (by simp),
    anchored_ncard (by decide) (by simp) (by simp),
    paths_count, paths_count, count_five, count_six]

theorem gained : (through changed (R 0 0) (L 0)).ncard = 333784566 := by
  rw [gained_eq, anchored_ncard (by decide) (by simp [changed, reverseArc])
    (by simp [changed, reverseArc, L, R, graph]), unchanged_paths, paths_count, count_zero]

theorem positive : 0 < numDirectedCycles graph := by
  rw [cycles_split graph (L 0) (R 0 0), lost]
  omega

theorem representative : numDirectedCycles graph < numDirectedCycles changed := by
  apply (reverse_count_iff (u := L 0) (v := R 0 0) (by decide)
    (oriented.2 _ _ (by simp))).mpr
  change (through graph (L 0) (R 0 0)).ncard < (through changed (R 0 0) (L 0)).ncard
  rw [lost, gained]
  decide

end AdamConjecture.Example
