/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Dilworth's theorem for finite sets

The proof is by the short induction usually attributed to F. Galvin, *A proof of Dilworth's chain
decomposition theorem*, Amer. Math. Monthly 101 (1994).
-/

@[expose] public section

universe u

namespace KonigSpecialCases

variable {P : Type u} [PartialOrder P]

/-- `F` has an antichain `A` and is covered by `|A|` chains, the fibres of `f`. -/
theorem dilworth (F : Finset P) : ∃ (A : Finset P) (f : P → ℕ), A ⊆ F ∧
    IsAntichain (· ≤ ·) (A : Set P) ∧ (∀ x ∈ F, f x < A.card) ∧
    ∀ x ∈ F, ∀ y ∈ F, f x = f y → x ≤ y ∨ y ≤ x := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, fun _ => 0, by simp, by simp, by simp, by simp⟩
  obtain ⟨a, haF, hamax⟩ := F.exists_maximal hne
  obtain ⟨B₀, f, hB₀, hanti₀, hlt, hch⟩ := ih (F.erase a) (Finset.erase_ssubset haF)
  set k := B₀.card with hk
  have hF' : ∀ x, x ∈ F.erase a ↔ x ≠ a ∧ x ∈ F := fun x => Finset.mem_erase
  -- the antichains of size `k` meet every chain
  have hits : ∀ B ⊆ F.erase a, IsAntichain (· ≤ ·) (B : Set P) → B.card = k →
      ∀ i < k, ∃ x ∈ B, f x = i := by
    intro B hB hBa hBk i hi
    have himg : B.image f = Finset.range k := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
        exact Finset.mem_range.2 (hlt x (hB hx))
      · rw [Finset.card_image_of_injOn, Finset.card_range, hBk]
        intro x hx y hy he
        by_contra hxy
        rcases hch x (hB hx) y (hB hy) he with q | q
        · exact hBa hx hy hxy q
        · exact hBa hy hx (Ne.symm hxy) q
    have := Finset.mem_range.2 hi
    rw [← himg] at this
    exact Finset.mem_image.1 this
  let good : P → Prop := fun x => ∃ B ⊆ F.erase a, IsAntichain (· ≤ ·) (B : Set P) ∧ B.card = k ∧
      x ∈ B
  have hg : ∀ i, ∃ x, i < k → good x ∧ x ∈ F.erase a ∧ f x = i ∧
      ∀ y, good y → f y = i → y ≤ x := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x₀, hx₀, hfx₀⟩ := hits B₀ hB₀ hanti₀ rfl i hi
      obtain ⟨x, hx, hmax⟩ := ((F.erase a).filter fun x => good x ∧ f x = i).exists_maximal
        ⟨x₀, Finset.mem_filter.2 ⟨hB₀ hx₀, ⟨B₀, hB₀, hanti₀, rfl, hx₀⟩, hfx₀⟩⟩
      obtain ⟨hxF, hxg, hxi⟩ := Finset.mem_filter.1 hx
      refine ⟨x, fun _ => ⟨hxg, hxF, hxi, fun y hy hyi => ?_⟩⟩
      obtain ⟨B, hB, -, -, hyB⟩ := id hy
      rcases hch y (hB hyB) x hxF (hyi.trans hxi.symm) with q | q
      · exact q
      · exact hmax (Finset.mem_filter.2 ⟨hB hyB, hy, hyi⟩) q
    · exact ⟨a, fun q => absurd q hi⟩
  choose g hg using hg
  have ginc : ∀ i < k, ∀ j < k, g i ≤ g j → i = j := by
    intro i hi j hj hle
    obtain ⟨⟨B, hB, hBa, hBk, hjB⟩, -, hfj, -⟩ := hg j hj
    obtain ⟨y, hyB, hyi⟩ := hits B hB hBa hBk i hi
    have hy := (hg i hi).2.2.2 y ⟨B, hB, hBa, hBk, hyB⟩ hyi
    by_contra hij
    exact hBa hyB hjB (fun e => hij (by rw [← hyi, e, hfj])) (hy.trans hle)
  let A' := (Finset.range k).image g
  have hA'mem : ∀ x, x ∈ A' ↔ ∃ i < k, g i = x := by
    intro x
    simp [A']
  have hA'F : A' ⊆ F.erase a := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := (hA'mem x).1 hx
    exact (hg i hi).2.1
  have hA'c : A'.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    exact ginc i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) he.le
  have hA'a : IsAntichain (· ≤ ·) (A' : Set P) := by
    intro x hx y hy hxy hle
    obtain ⟨i, hi, rfl⟩ := (hA'mem x).1 hx
    obtain ⟨j, hj, rfl⟩ := (hA'mem y).1 hy
    exact hxy (by rw [ginc i hi j hj hle])
  have hnlt : ∀ x ∈ F, a ≤ x → x = a := fun x hx q => le_antisymm (hamax hx q) q
  by_cases hcase : ∃ i < k, g i ≤ a
  · -- remove the chain formed by `a` and the elements below `g i`
    obtain ⟨i, hi, hia⟩ := hcase
    let K := F.filter fun x => x = a ∨ (f x = i ∧ x ≤ g i)
    have hKmem : ∀ x, x ∈ K ↔ x ∈ F ∧ (x = a ∨ (f x = i ∧ x ≤ g i)) := fun x => Finset.mem_filter
    have hKF : F \ K ⊂ F := Finset.sdiff_ssubset (Finset.filter_subset _ _)
      ⟨a, (hKmem a).2 ⟨haF, Or.inl rfl⟩⟩
    obtain ⟨A₂, f₂, hA₂, hA₂a, hlt₂, hch₂⟩ := ih (F \ K) hKF
    have hA₂F : A₂ ⊆ F.erase a := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (hA₂ hx)
      exact (hF' x).2 ⟨fun e => h2 ((hKmem x).2 ⟨h1, Or.inl e⟩), h1⟩
    have hle : A₂.card ≤ k := by
      rw [← Finset.card_range k]
      refine Finset.card_le_card_of_injOn f
        (fun x hx => Finset.mem_coe.2 (Finset.mem_range.2 (hlt x (hA₂F hx)))) ?_
      intro x hx y hy he
      by_contra hxy
      rcases hch x (hA₂F hx) y (hA₂F hy) he with q | q
      · exact hA₂a hx hy hxy q
      · exact hA₂a hy hx (Ne.symm hxy) q
    have hne : A₂.card ≠ k := by
      intro he
      obtain ⟨y, hy, hyi⟩ := hits A₂ hA₂F hA₂a he i hi
      have := (hg i hi).2.2.2 y ⟨A₂, hA₂F, hA₂a, he, hy⟩ hyi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (hA₂ hy)
      exact h2 ((hKmem y).2 ⟨h1, Or.inr ⟨hyi, this⟩⟩)
    refine ⟨A', fun x => if x ∈ K then k - 1 else f₂ x,
      hA'F.trans (Finset.erase_subset _ _), hA'a, ?_, ?_⟩
    · intro x hx
      rw [hA'c]
      by_cases hxK : x ∈ K
      · simp only [hxK, ite_true]
        omega
      · have := hlt₂ x (Finset.mem_sdiff.2 ⟨hx, hxK⟩)
        simp only [hxK, ite_false]
        omega
    · intro x hx y hy he
      by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
      · rcases ((hKmem x).1 hxK).2 with rfl | ⟨h1, h2⟩ <;>
          rcases ((hKmem y).1 hyK).2 with h3 | ⟨h3, h4⟩
        · exact Or.inl h3.ge
        · exact Or.inr (h4.trans hia)
        · exact Or.inl (h3 ▸ h2.trans hia)
        · by_cases hxa : x = a
          · exact Or.inr (hxa ▸ h4.trans hia)
          by_cases hya : y = a
          · exact Or.inl (hya ▸ h2.trans hia)
          exact hch x ((hF' x).2 ⟨hxa, hx⟩) y ((hF' y).2 ⟨hya, hy⟩) (h1.trans h3.symm)
      · have := hlt₂ y (Finset.mem_sdiff.2 ⟨hy, hyK⟩)
        simp only [hxK, hyK, ite_true, ite_false] at he
        omega
      · have := hlt₂ x (Finset.mem_sdiff.2 ⟨hx, hxK⟩)
        simp only [hxK, hyK, ite_true, ite_false] at he
        omega
      · simp only [hxK, hyK, ite_false] at he
        exact hch₂ x (Finset.mem_sdiff.2 ⟨hx, hxK⟩) y (Finset.mem_sdiff.2 ⟨hy, hyK⟩) he
  · -- `a` is incomparable with every `g i`
    push Not at hcase
    have haA' : a ∉ A' := fun q => Finset.notMem_erase a F (hA'F q)
    refine ⟨insert a A', fun x => if x = a then k else f x,
      Finset.insert_subset haF (hA'F.trans (Finset.erase_subset _ _)), ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine hA'a.insert (fun b hb hab hle => ?_) (fun b hb hab hle => ?_)
      · obtain ⟨i, hi, rfl⟩ := (hA'mem b).1 hb
        exact hcase i hi hle
      · obtain ⟨i, hi, rfl⟩ := (hA'mem b).1 hb
        exact hab (hnlt _ (Finset.mem_erase.1 (hA'F hb)).2 hle).symm
    · intro x hx
      rw [Finset.card_insert_of_notMem haA', hA'c]
      by_cases hxa : x = a
      · simp [hxa]
      · have := hlt x ((hF' x).2 ⟨hxa, hx⟩)
        simp only [hxa, ite_false]
        omega
    · intro x hx y hy he
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact Or.inl (hxa.trans hya.symm).le
      · have := hlt y ((hF' y).2 ⟨hya, hy⟩)
        simp only [hxa, hya, ite_true, ite_false] at he
        omega
      · have := hlt x ((hF' x).2 ⟨hxa, hx⟩)
        simp only [hxa, hya, ite_true, ite_false] at he
        omega
      · simp only [hxa, hya, ite_false] at he
        exact hch x ((hF' x).2 ⟨hxa, hx⟩) y ((hF' y).2 ⟨hya, hy⟩) he

end KonigSpecialCases
