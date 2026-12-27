/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# Balanced orientations of graphs with even degrees

Every finite multigraph with even degrees has an orientation in which half of the edges of each cut
leave it. Each vertex `v` offers `degree G v / 2` slots for outgoing edges, and Hall's theorem gives
each edge a slot at one of its ends.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[expose] public section

namespace NashWilliams
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The vertex from which `e` leaves in the orientation `o`. -/
def tail (G : Graph V E) (o : E → Bool) (e : E) : V := if o e then G.left e else G.right e

/-- The edges that leave the vertices of `S` are those inside `S` and those that leave `S`. -/
theorem sum_card_tail (G : Graph V E) (o : E → Bool) (S : Finset V) :
    ∑ v ∈ S, (univ.filter fun e => tail G o e = v).card =
      (univ.filter fun e => G.left e ∈ S ∧ G.right e ∈ S).card + (outCut G o S).card := by
  simp only [outCut, card_filter]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [sum_ite_eq]
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S <;> cases ho : o e <;>
    simp [tail, hl, hr, ho]

/-- If half of the degree of each vertex leaves it, half of each cut leaves it. -/
theorem balanced_cuts_of_tails (G : Graph V E) (o : E → Bool)
    (h : ∀ v, 2 * (univ.filter fun e => tail G o e = v).card = degree G v) (S : Finset V) :
    2 * (outCut G o S).card = (cut G S).card := by
  have h1 := sum_card_tail G o S
  have h2 := degree_sum_cut G S
  have h3 : 2 * ∑ v ∈ S, (univ.filter fun e => tail G o e = v).card = ∑ v ∈ S, degree G v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => h v
  omega

/-- The slots for outgoing edges. -/
abbrev Slot (G : Graph V E) := Σ v : V, Fin (degree G v / 2)

theorem two_mul_card_slots (G : Graph V E) (h : ∀ v, Even (degree G v)) (A : Finset V) :
    2 * (univ.filter fun s : Slot G => s.1 ∈ A).card = ∑ v ∈ A, degree G v := by
  have hs : (univ.filter fun s : Slot G => s.1 ∈ A) = A.sigma fun _ => univ := by
    ext s; simp
  rw [hs, card_sigma, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [card_univ, Fintype.card_fin, Nat.mul_div_cancel' (h v).two_dvd]

theorem two_mul_card_edges (G : Graph V E) : 2 * Fintype.card E = ∑ v, degree G v := by
  rw [degree_sum_cut]
  simp [cut, card_univ]

/-- Hall's condition: the edges of `F` fit in the slots of their ends. -/
theorem two_mul_card_le_touched (G : Graph V E) (F : Finset E) :
    2 * F.card ≤ ∑ v ∈ F.image G.left ∪ F.image G.right, degree G v := by
  rw [degree_sum_cut]
  have hsub : F ⊆ univ.filter fun e => G.left e ∈ F.image G.left ∪ F.image G.right ∧
      G.right e ∈ F.image G.left ∪ F.image G.right := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ he),
      mem_union_right _ (mem_image_of_mem _ he)⟩
  have := card_le_card hsub
  omega

/-- A balanced orientation: half of the degree of each vertex leaves it. -/
theorem exists_balanced_tails (G : Graph V E) (h : ∀ v, Even (degree G v)) :
    ∃ o : E → Bool, ∀ v, 2 * (univ.filter fun e => tail G o e = v).card = degree G v := by
  classical
  let T : E → Finset (Slot G) := fun e => univ.filter fun s => s.1 = G.left e ∨ s.1 = G.right e
  have hall (F : Finset E) : F.card ≤ (F.biUnion T).card := by
    have hT : F.biUnion T =
        univ.filter fun s : Slot G => s.1 ∈ F.image G.left ∪ F.image G.right := by
      ext s
      simp only [T, mem_biUnion, mem_filter, mem_univ, true_and, mem_union, mem_image]
      constructor
      · rintro ⟨e, he, h | h⟩
        · exact Or.inl ⟨e, he, h.symm⟩
        · exact Or.inr ⟨e, he, h.symm⟩
      · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
        · exact ⟨e, he, Or.inl h.symm⟩
        · exact ⟨e, he, Or.inr h.symm⟩
    have h1 := two_mul_card_le_touched G F
    rw [← two_mul_card_slots G h, ← hT] at h1
    omega
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  have hcard : Fintype.card E = Fintype.card (Slot G) := by
    have h1 := two_mul_card_edges G
    rw [← two_mul_card_slots G h] at h1
    simp only [mem_univ, filter_true, card_univ] at h1
    omega
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  refine ⟨fun e => decide ((f e).1 = G.left e), fun v => ?_⟩
  have htail (e : E) : tail G (fun e => decide ((f e).1 = G.left e)) e = (f e).1 := by
    by_cases he : (f e).1 = G.left e
    · simp [tail, he]
    · have := (mem_filter.mp (hf e)).2.resolve_left he
      rw [this] at he
      simp [tail, this, he]
  have hc : (univ.filter fun e => (f e).1 = v).card =
      (univ.filter fun s : Slot G => s.1 ∈ ({v} : Finset V)).card := by
    apply card_bijective f hbij
    intro e; simp
  simp only [htail]
  rw [hc, two_mul_card_slots G h, sum_singleton]

/-- The balanced orientation, in terms of cuts. -/
theorem exists_balanced_orientation (G : Graph V E) (h : ∀ v, Even (degree G v)) :
    ∃ o : E → Bool, ∀ S : Finset V, 2 * (outCut G o S).card = (cut G S).card := by
  obtain ⟨o, ho⟩ := exists_balanced_tails G h
  exact ⟨o, balanced_cuts_of_tails G o ho⟩

end NashWilliams
