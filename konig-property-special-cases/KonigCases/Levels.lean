/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.Basic

/-!
# From a strongly maximal chain to a partition

For a finite set the partition is given by a height function. The general case follows by
compactness, since every element is incomparable with finitely many elements of the chain.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

variable {P : Type u} [PartialOrder P]

/-- `C` is strongly maximal: no finite exchange makes it larger. -/
def StronglyMaximal (C : Set P) : Prop :=
  ∀ R Q : Finset P, (R : Set P) ⊆ C → (Q : Set P) ⊆ Cᶜ →
    IsChain (· ≤ ·) (C \ R ∪ Q) → Q.card ≤ R.card

/-- `C` meets every part of some partition of `P` into antichains in exactly one element. -/
def IsSpine (C : Set P) : Prop :=
  ∃ 𝒜 : Set (Set P), (∀ A ∈ 𝒜, IsAntichain (· ≤ ·) A) ∧
    (∅ ∉ 𝒜 ∧ ∀ x : P, ∃! A, A ∈ 𝒜 ∧ x ∈ A) ∧
    ∀ A ∈ 𝒜, ∃! c, c ∈ A ∧ c ∈ C

/-- A height function on a finite set `Y` whose chains have at most `N` elements. -/
theorem exists_height (Y : Finset P) (N : ℕ)
    (hN : ∀ D : Finset P, D ⊆ Y → IsChain (· ≤ ·) (D : Set P) → D.card ≤ N) :
    ∃ h : P → ℕ, (∀ y ∈ Y, 1 ≤ h y ∧ h y ≤ N) ∧ ∀ y ∈ Y, ∀ z ∈ Y, y < z → h y < h z := by
  classical
  let F : P → Finset (Finset P) := fun y =>
    Y.powerset.filter fun D => IsChain (· ≤ ·) (D : Set P) ∧ y ∈ D ∧ ∀ d ∈ D, d ≤ y
  have hF : ∀ y D, D ∈ F y ↔ D ⊆ Y ∧ IsChain (· ≤ ·) (D : Set P) ∧ y ∈ D ∧ ∀ d ∈ D, d ≤ y := by
    intro y D
    simp [F]
  have hs : ∀ y ∈ Y, {y} ∈ F y := fun y hy => by
    rw [hF]
    simp [hy]
  refine ⟨fun y => (F y).sup Finset.card, fun y hy => ⟨?_, ?_⟩, fun y hy z hz hyz => ?_⟩
  · simpa using Finset.le_sup (f := Finset.card) (hs y hy)
  · refine Finset.sup_le fun D hD => ?_
    rw [hF] at hD
    exact hN D hD.1 hD.2.1
  · obtain ⟨D, hD, he⟩ := Finset.exists_mem_eq_sup (F y) ⟨_, hs y hy⟩ Finset.card
    show (F y).sup Finset.card < (F z).sup Finset.card
    rw [he]
    rw [hF] at hD
    have hzD : z ∉ D := fun h => absurd (hD.2.2.2 z h) (not_le_of_gt hyz)
    have : insert z D ∈ F z := by
      rw [hF]
      refine ⟨Finset.insert_subset hz hD.1, ?_, by simp, ?_⟩
      · rw [Finset.coe_insert]
        exact hD.2.1.insert fun b hb _ => Or.inr ((hD.2.2.2 b hb).trans hyz.le)
      · intro d hd
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact le_rfl
        · exact (hD.2.2.2 d hd).trans hyz.le
    have := Finset.le_sup (f := Finset.card) this
    rw [Finset.card_insert_of_notMem hzD] at this
    omega

/-- The finite case of the compactness argument. -/
theorem finite_levels (h1 : H1 P) {C : Set P} (hC : IsChain (· ≤ ·) C) (hm : StronglyMaximal C)
    (X : Finset P) :
    ∃ φ : P → P, (∀ x ∈ X, φ x ∈ C ∧ (φ x = x ∨ Inc (φ x) x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → φ x = φ y → Inc x y := by
  classical
  have hfin : ∀ x : P, {c | c ∈ C ∧ (c = x ∨ Inc c x)}.Finite := by
    intro x
    obtain ⟨d, hd⟩ := (h1 x).union (bddChains_singleton x)
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
    have := hd t (hC.mono fun c hc => (ht hc).1) fun c hc => by
      rcases (ht hc).2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    omega
  let C' : Finset P := X.biUnion fun x => (hfin x).toFinset
  have hC' : ∀ c, c ∈ C' ↔ ∃ x ∈ X, c ∈ C ∧ (c = x ∨ Inc c x) := by
    intro c
    simp only [C', Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hC'C : ∀ c ∈ C', c ∈ C := fun c hc => by
    obtain ⟨x, -, h, -⟩ := (hC' c).1 hc
    exact h
  have hcomp : ∀ y ∈ X ∪ C', ∀ c ∈ C, c ∉ C' → c ≤ y ∨ y ≤ c := by
    intro y hy c hc hcC
    rcases Finset.mem_union.1 hy with hy | hy
    · by_contra hne
      push Not at hne
      exact hcC ((hC' c).2 ⟨y, hy, hc, Or.inr hne⟩)
    · exact hC.total hc (hC'C y hy)
  have hYC : ∀ y ∈ X ∪ C', y ∈ C → y ∈ C' := by
    intro y hy hyC
    rcases Finset.mem_union.1 hy with hy | hy
    · exact (hC' y).2 ⟨y, hy, hyC, Or.inl rfl⟩
    · exact hy
  -- every chain of `Y` has at most `|C'|` elements
  have hN : ∀ D : Finset P, D ⊆ X ∪ C' → IsChain (· ≤ ·) (D : Set P) → D.card ≤ C'.card := by
    intro D hDY hD
    have := hm (C' \ D) (D \ C') (fun c hc => hC'C c (Finset.mem_sdiff.1 hc).1)
      (fun q hq hqC => (Finset.mem_sdiff.1 hq).2 (hYC q (hDY (Finset.mem_sdiff.1 hq).1) hqC)) (by
        have hcl : ∀ a ∈ C \ ↑(C' \ D) ∪ ↑(D \ C'), a ∈ D ∨ (a ∈ C ∧ a ∉ C') := by
          intro a ha
          simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff] at ha
          tauto
        intro a ha b hb hab
        rcases hcl a ha with ha | ha <;> rcases hcl b hb with hb | hb
        · exact hD ha hb hab
        · exact (hcomp a (hDY ha) b hb.1 hb.2).symm
        · exact hcomp b (hDY hb) a ha.1 ha.2
        · exact hC ha.1 hb.1 hab)
    have e1 := Finset.card_sdiff_add_card_inter C' D
    have e2 := Finset.card_sdiff_add_card_inter D C'
    rw [Finset.inter_comm] at e2
    omega
  obtain ⟨h, hh, hlt⟩ := exists_height (X ∪ C') C'.card hN
  have hinc : ∀ y ∈ X ∪ C', ∀ z ∈ X ∪ C', y ≠ z → h y = h z → Inc y z := by
    intro y hy z hz hne he
    refine ⟨fun hle => ?_, fun hle => ?_⟩
    · have := hlt y hy z hz (lt_of_le_of_ne hle hne)
      omega
    · have := hlt z hz y hy (lt_of_le_of_ne hle hne.symm)
      omega
  have himg : C'.image h = Finset.Icc 1 C'.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro n hn
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_Icc.2 (hh c (Finset.mem_union_right _ hc))
    · rw [Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb he
        by_contra hne
        have hi := hinc a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hne he
        rcases hC.total (hC'C a ha) (hC'C b hb) with h | h
        · exact hi.1 h
        · exact hi.2 h
  have hex : ∀ x : P, ∃ c, x ∈ X → c ∈ C' ∧ h c = h x := by
    intro x
    by_cases hx : x ∈ X
    · have : h x ∈ C'.image h := by
        rw [himg]
        exact Finset.mem_Icc.2 (hh x (Finset.mem_union_left _ hx))
      obtain ⟨c, hc, he⟩ := Finset.mem_image.1 this
      exact ⟨c, fun _ => ⟨hc, he⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose φ hφ using hex
  refine ⟨φ, fun x hx => ⟨hC'C _ (hφ x hx).1, ?_⟩, fun x hx y hy hne he => ?_⟩
  · by_cases hne : φ x = x
    · exact Or.inl hne
    · exact Or.inr (hinc _ (Finset.mem_union_right _ (hφ x hx).1) x
        (Finset.mem_union_left _ hx) hne (hφ x hx).2)
  · refine hinc x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hne ?_
    rw [← (hφ x hx).2, ← (hφ y hy).2, he]

theorem spine_of_stronglyMaximal (h1 : H1 P) {C : Set P} (hC : IsChain (· ≤ ·) C)
    (hm : StronglyMaximal C) : IsSpine C := by
  classical
  let β : P → Type u := fun x => {c : P // c ∈ C ∧ (c = x ∨ Inc c x)}
  have hβ : ∀ x, Finite (β x) := by
    intro x
    obtain ⟨d, hd⟩ := (h1 x).union (bddChains_singleton x)
    by_contra hinf
    have hinf : {c | c ∈ C ∧ (c = x ∨ Inc c x)}.Infinite := hinf
    obtain ⟨t, ht, hcard⟩ := hinf.exists_subset_card_eq (d + 1)
    have := hd t (hC.mono fun c hc => (ht hc).1) fun c hc => by
      rcases (ht hc).2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    omega
  have hne : ∀ x, Nonempty (β x) := by
    intro x
    obtain ⟨φ, hφ, -⟩ := finite_levels h1 hC hm {x}
    exact ⟨⟨φ x, hφ x (by simp)⟩⟩
  have hg : ∀ X : Finset P, ∃ g : (x : P) → β x,
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (g x).1 = (g y).1 → Inc x y := by
    intro X
    obtain ⟨φ, hφ, hφ'⟩ := finite_levels h1 hC hm X
    refine ⟨fun x => if h : x ∈ X then ⟨φ x, hφ x h⟩ else (hne x).some, ?_⟩
    intro x hx y hy hxy he
    simp only [hx, hy, dite_eq_left] at he
    exact hφ' x hx y hy hxy he
  choose g hg using hg
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  have hinc : ∀ x y, x ≠ y → (χ x).1 = (χ y).1 → Inc x y := by
    intro x y hxy he
    obtain ⟨t, hst, ht⟩ := hχ {x, y}
    refine hg t x (hst (by simp)) y (hst (by simp)) hxy ?_
    rw [← ht x (by simp), ← ht y (by simp), he]
  have hfix : ∀ c ∈ C, (χ c).1 = c := by
    intro c hc
    rcases (χ c).2.2 with h | h
    · exact h
    · rcases hC.total (χ c).2.1 hc with h' | h'
      · exact absurd h' h.1
      · exact absurd h' h.2
  refine ⟨{A | ∃ c ∈ C, A = {x | (χ x).1 = c}}, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro A ⟨c, hc, rfl⟩ x hx y hy hxy
    exact (hinc x y hxy (hx.trans hy.symm)).1
  · rintro ⟨c, hc, he⟩
    have : c ∈ (∅ : Set P) := he ▸ hfix c hc
    exact this
  · intro x
    refine ⟨{y | (χ y).1 = (χ x).1}, ⟨⟨_, (χ x).2.1, rfl⟩, rfl⟩, ?_⟩
    rintro A ⟨⟨c, hc, rfl⟩, hx⟩
    have hx : (χ x).1 = c := hx
    rw [hx]
  · rintro A ⟨c, hc, rfl⟩
    refine ⟨c, ⟨hfix c hc, hc⟩, ?_⟩
    rintro e ⟨he, heC⟩
    have he : (χ e).1 = c := he
    rw [← he, hfix e heC]

end KonigSpecialCases
