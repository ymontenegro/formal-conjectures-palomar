/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Chains, antichains and two consequences of the hypothesis

If every element of `P` lies in finitely many maximal antichains, then the chains of elements
incomparable with a given one are bounded (`H1`), and two forbidden configurations of sequences do
not occur (`H2` and `H2'`). The rest of the proof for orders uses only these properties.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

variable {P : Type u}

/-- Incomparable, hence different. -/
def Inc [PartialOrder P] (x y : P) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

/-- The sizes of the finite chains contained in `S` are bounded. -/
def BddChains [PartialOrder P] (S : Set P) : Prop :=
  ∃ d : ℕ, ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → (∀ c ∈ s, c ∈ S) → s.card ≤ d

def H1 (P : Type u) [PartialOrder P] : Prop := ∀ x : P, BddChains {c | ¬ c ≤ x ∧ ¬ x ≤ c}

def H2 (P : Type u) [PartialOrder P] : Prop :=
  ¬ ∃ a b : ℕ → P, (∀ i j, i ≠ j → ¬ a i ≤ a j) ∧ (∀ i j, i ≠ j → ¬ b i ≤ b j) ∧
      (∀ n, a n < b n) ∧ ∀ n m, n < m → ¬ a n ≤ b m ∧ ¬ b m ≤ a n

def H2' (P : Type u) [PartialOrder P] : Prop :=
  ¬ ∃ a b : ℕ → P, (∀ i j, i ≠ j → ¬ a i ≤ a j) ∧ (∀ i j, i ≠ j → ¬ b i ≤ b j) ∧
      (∀ n, b n < a n) ∧ ∀ n m, n < m → ¬ a n ≤ b m ∧ ¬ b m ≤ a n

/-- The reverse order, on the same type. -/
abbrev inv (i : PartialOrder P) : PartialOrder P where
  le a b := b ≤ a
  lt a b := b < a
  le_refl := le_refl
  le_trans _ _ _ h k := le_trans k h
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := b) (b := a)
  le_antisymm _ _ h k := le_antisymm k h

theorem chain_inv [i : PartialOrder P] {s : Set P} (h : IsChain (· ≤ ·) s) :
    @IsChain P (inv i).le s := fun _ ha _ hb hab => (h ha hb hab).symm

theorem chain_of_inv [i : PartialOrder P] {s : Set P} (h : @IsChain P (inv i).le s) :
    IsChain (· ≤ ·) s := fun _ ha _ hb hab => (h ha hb hab).symm

theorem bddChains_inv [i : PartialOrder P] {S : Set P} (h : BddChains S) : @BddChains P
    (inv i) S := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun s hs => hd s (chain_of_inv hs)⟩

theorem bddChains_of_inv [i : PartialOrder P] {S : Set P} (h : @BddChains P (inv i) S) :
    BddChains S := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun s hs => hd s (chain_inv hs)⟩

theorem h1_inv [i : PartialOrder P] (h : H1 P) : @H1 P (inv i) := by
  intro x
  obtain ⟨d, hd⟩ := h x
  exact ⟨d, fun s hs hc => hd s (chain_of_inv hs) fun c hcs => ⟨(hc c hcs).2, (hc c hcs).1⟩⟩

theorem h2_inv [i : PartialOrder P] (h : H2' P) : @H2 P (inv i) := by
  rintro ⟨a, b, ha, hb, hab, hn⟩
  exact h ⟨a, b, fun i j hij => ha j i hij.symm, fun i j hij => hb j i hij.symm, hab,
    fun n m hnm => ⟨(hn n m hnm).2, (hn n m hnm).1⟩⟩

theorem h2'_inv [i : PartialOrder P] (h : H2 P) : @H2' P (inv i) := by
  rintro ⟨a, b, ha, hb, hab, hn⟩
  exact h ⟨a, b, fun i j hij => ha j i hij.symm, fun i j hij => hb j i hij.symm, hab,
    fun n m hnm => ⟨(hn n m hnm).2, (hn n m hnm).1⟩⟩

section
variable [PartialOrder P]

theorem Inc.symm {x y : P} (h : Inc x y) : Inc y x := ⟨h.2, h.1⟩

theorem BddChains.mono {S T : Set P} (h : BddChains T) (hST : S ⊆ T) : BddChains S := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun s hs hc => hd s hs fun c hcs => hST (hc c hcs)⟩

theorem BddChains.union {S T : Set P} (hS : BddChains S) (hT : BddChains T) : BddChains
    (S ∪ T) := by
  classical
  obtain ⟨d, hd⟩ := hS
  obtain ⟨e, he⟩ := hT
  refine ⟨d + e, fun s hs hc => ?_⟩
  have h1 := hd (s.filter (· ∈ S)) (hs.mono (by intro x; simp; tauto)) (by simp)
  have h2 := he (s.filter (· ∉ S)) (hs.mono (by intro x; simp; tauto)) (by
    intro c hcs
    rw [Finset.mem_filter] at hcs
    exact (hc c hcs.1).resolve_left hcs.2)
  have := Finset.card_filter_add_card_filter_not (s := s) (· ∈ S)
  omega

theorem bddChains_empty : BddChains (∅ : Set P) :=
  ⟨0, fun s _ hc => by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun x hx => hc x hx⟩

theorem bddChains_singleton (x : P) : BddChains {x} :=
  ⟨1, fun _ _ hc => Finset.card_le_one.2 fun a ha b hb => (hc a ha).trans (hc b hb).symm⟩

/-- An infinite increasing sequence does not fit in a set with bounded chains. -/
theorem not_bddChains_seq {S : Set P} (hS : BddChains S) (f : ℕ → P) (hf : ∀ n, f n ∈ S)
    (hm : ∀ n m, n < m → f n < f m) : False := by
  classical
  obtain ⟨d, hd⟩ := hS
  have hmono : StrictMono f := fun n m h => hm n m h
  have h := hd ((Finset.range (d + 1)).image f) (by
    intro a ha b hb _
    simp only [Finset.coe_image, Set.mem_image] at ha hb
    obtain ⟨n, -, rfl⟩ := ha
    obtain ⟨m, -, rfl⟩ := hb
    rcases le_total n m with h | h
    · exact Or.inl (hmono.monotone h)
    · exact Or.inr (hmono.monotone h)) (by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hc
    exact hf n)
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range] at h
  omega

/-- Every antichain lies in a maximal one. -/
theorem exists_maxAntichain {S : Set P} (hS : IsAntichain (· ≤ ·) S) :
    ∃ A, IsMaxAntichain (· ≤ ·) A ∧ S ⊆ A := by
  obtain ⟨A, hSA, hA⟩ := zorn_subset_nonempty {A : Set P | IsAntichain (· ≤ ·) A}
    (fun c hc hcc _ => ⟨⋃₀ c, by
      intro a ha b hb hab
      obtain ⟨s, hs, has⟩ := ha
      obtain ⟨t, ht, hbt⟩ := hb
      rcases hcc.total hs ht with h | h
      · exact hc ht (h has) hbt hab
      · exact hc hs has (h hbt) hab, fun s hs => Set.subset_sUnion_of_mem hs⟩) S hS
  exact ⟨A, ⟨hA.prop, fun t ht hAt => hA.eq_of_subset ht hAt⟩, hSA⟩

theorem h1_of_finite
    (h : ∀ x : P, {A : Set P | IsMaxAntichain (· ≤ ·) A ∧ x ∈ A}.Finite) : H1 P := by
  classical
  intro x
  refine ⟨(h x).toFinset.card, fun s hs hc => ?_⟩
  have key : ∀ c : P, ∃ A, c ∈ s → (IsMaxAntichain (· ≤ ·) A ∧ x ∈ A) ∧ c ∈ A := by
    intro c
    by_cases hcs : c ∈ s
    · obtain ⟨A, hA, hsub⟩ := exists_maxAntichain (S := ({x, c} : Set P)) (by
        intro a ha b hb hab
        have := hc c hcs
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact this.2
        · exact this.1
        · exact absurd rfl hab)
      exact ⟨A, fun _ => ⟨⟨hA, hsub (by simp)⟩, hsub (by simp)⟩⟩
    · exact ⟨∅, fun h => absurd h hcs⟩
  choose A hA using key
  refine Finset.card_le_card_of_injOn A (fun c hcs => by simpa using (hA c hcs).1) ?_
  intro a ha b hb hab
  by_contra hne
  have h1 := (hA a ha).2
  have h2 := (hA b hb).2
  rw [← hab] at h2
  have anti := (hA a ha).1.1.isAntichain
  rcases hs ha hb hne with h | h
  · exact anti h1 h2 hne h
  · exact anti h2 h1 (Ne.symm hne) h

/-- Both halves of the second property: it is enough that `a n` and `b n` are comparable and
different. -/
theorem h2_aux
    (h : ∀ x : P, {A : Set P | IsMaxAntichain (· ≤ ·) A ∧ x ∈ A}.Finite)
    (a b : ℕ → P) (ha : ∀ i j, i ≠ j → ¬ a i ≤ a j) (hb : ∀ i j, i ≠ j → ¬ b i ≤ b j)
    (hab : ∀ n, a n < b n ∨ b n < a n)
    (hn : ∀ n m, n < m → ¬ a n ≤ b m ∧ ¬ b m ≤ a n) : False := by
  have key : ∀ t : ℕ, ∃ A, IsMaxAntichain (· ≤ ·) A ∧
      {x | (∃ i ≤ t, x = a i) ∨ ∃ j > t, x = b j} ⊆ A := by
    intro t
    apply exists_maxAntichain
    rintro x (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) y (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) hxy
    · exact ha i j fun h => hxy (by rw [h])
    · exact (hn i j (by omega)).1
    · exact (hn j i (by omega)).2
    · exact hb i j fun h => hxy (by rw [h])
  choose A hA hsub using key
  have hlt : ∀ t t', t < t' → A t ≠ A t' := by
    intro t t' htt he
    have h1 : b (t + 1) ∈ A t := hsub t (Or.inr ⟨t + 1, by omega, rfl⟩)
    have h2 : a (t + 1) ∈ A t := he ▸ hsub t' (Or.inl ⟨t + 1, by omega, rfl⟩)
    have anti := (hA t).isAntichain
    rcases hab (t + 1) with h | h
    · exact anti h2 h1 h.ne h.le
    · exact anti h1 h2 h.ne h.le
  have hinj : Function.Injective A := by
    intro t t' he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hlt _ _ h he
    · exact hlt _ _ h he.symm
  exact Set.infinite_of_injective_forall_mem
    (s := {A : Set P | IsMaxAntichain (· ≤ ·) A ∧ a 0 ∈ A}) hinj
    (fun t => ⟨hA t, hsub t (Or.inl ⟨0, by omega, rfl⟩)⟩) (h (a 0))

theorem h2_of_finite
    (h : ∀ x : P, {A : Set P | IsMaxAntichain (· ≤ ·) A ∧ x ∈ A}.Finite) : H2 P :=
  fun ⟨a, b, ha, hb, hab, hn⟩ => h2_aux h a b ha hb (fun n => Or.inl (hab n)) hn

theorem h2'_of_finite
    (h : ∀ x : P, {A : Set P | IsMaxAntichain (· ≤ ·) A ∧ x ∈ A}.Finite) : H2' P :=
  fun ⟨a, b, ha, hb, hab, hn⟩ => h2_aux h a b ha hb (fun n => Or.inr (hab n)) hn

end
end KonigSpecialCases
