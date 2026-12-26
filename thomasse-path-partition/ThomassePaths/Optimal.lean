/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ThomassePaths.Stability
import Mathlib.Tactic

/-!
# The bound `α - 1` is optimal for `α ≥ 2`

The example is the star with centre `none`, `a` other vertices, and arcs in both directions.
-/

@[expose] public section

open Relation

namespace Thomasse

/-- The star with arcs in both directions between the centre `none` and `a` other vertices. -/
def star (a : ℕ) : Digraph (Option (Fin a)) := ⟨fun u v => u.isSome ≠ v.isSome⟩

theorem star_strong (a : ℕ) (u v) : ReflTransGen (star a).Adj u v := by
  have h1 : ∀ u, ReflTransGen (star a).Adj u none := by
    rintro (_ | u)
    · exact .refl
    · exact .single (by simp [star])
  have h2 : ∀ u, ReflTransGen (star a).Adj none u := by
    rintro (_ | u)
    · exact .refl
    · exact .single (by simp [star])
  exact (h1 u).trans (h2 v)

theorem star_indepNum (a : ℕ) (ha : 1 ≤ a) : (star a).toSimpleGraphInclusive.indepNum = a := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_card_eq_indepNum (star a)
    rw [← hc]
    by_cases h : none ∈ S
    · have : S ⊆ {none} := by
        intro x hx
        by_contra hne
        rw [Finset.mem_singleton] at hne
        refine hS none h x hx (Ne.symm hne) ?_
        cases x <;> simp_all [star]
      exact (Finset.card_le_card this).trans (by simpa using ha)
    · have : S ⊆ Finset.univ.image some := by
        intro x hx
        cases x with
        | none => exact absurd hx h
        | some i => simp
      exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  · have := card_le_indepNum (star a) (Finset.univ.image some) (by simp [star])
    rwa [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_fin] at this

/-- Every spanning arborescence of the star has at least `a - 1` leaves. -/
theorem star_leaves (a : ℕ) (r : Option (Fin a)) (p : Option (Fin a) → Option (Fin a))
    (hp : ∀ v, v ≠ r → (star a).Adj (p v) v) : a - 1 ≤ {v | ∀ w, w ≠ r → p w ≠ v}.ncard := by
  classical
  -- the parent of a vertex other than the centre is the centre; the centre has at most one parent
  have hsub : (Finset.univ.image some).erase (p none) ⊆
      ({v | ∀ w, w ≠ r → p w ≠ v} : Set (Option (Fin a))).toFinset := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv2
    rw [Set.mem_toFinset]
    intro w hw e
    cases w with
    | none => exact hv1 e.symm
    | some j => have := hp _ hw; rw [e] at this; simp [star] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.image (some : Fin a → _))
    (a := p none)
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_fin] at h2
  rw [Set.ncard_eq_toFinset_card']
  exact h2.trans h1

theorem star_path {a : ℕ} (l : List (Option (Fin a))) (hl : l.IsChain (star a).Adj) :
    l.countP Option.isSome ≤ l.countP Option.isNone + 1 ∧
      (l.head? = some none → l.countP Option.isSome ≤ l.countP Option.isNone) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.isChain_cons.1 hl
    obtain ⟨h1, h2⟩ := ih hl'
    cases x with
    | none =>
      simp only [List.countP_cons, List.head?_cons]
      simp
      omega
    | some i =>
      have : l.countP Option.isSome ≤ l.countP Option.isNone := by
        cases l with
        | nil => simp
        | cons y t =>
          have := hx y (by simp)
          cases y with
          | none => exact h2 rfl
          | some j => simp [star] at this
      simpa using this

/-- Every partition of the star into paths has at least `a - 1` paths. -/
theorem star_paths (a : ℕ) (P : List (List (Option (Fin a))))
    (hP : ∀ l ∈ P, l.IsChain (star a).Adj) (hnd : P.flatten.Nodup) (hall : ∀ v, v ∈ P.flatten) :
    a - 1 ≤ P.length := by
  classical
  have h1 : P.flatten.countP Option.isSome ≤ P.flatten.countP Option.isNone + P.length := by
    clear hnd hall
    induction P with
    | nil => simp
    | cons l P ih =>
      have := ih fun l' h => hP l' (List.mem_cons_of_mem _ h)
      have := (star_path l (hP l (by simp))).1
      simp only [List.flatten_cons, List.countP_append, List.length_cons]
      omega
  have h2 : P.flatten.length = a + 1 := by
    rw [← List.toFinset_card_of_nodup hnd,
      Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (hall v)]
    simp
  have h3 : P.flatten.countP Option.isNone ≤ 1 := by
    have h4 := List.nodup_iff_count_le_one.1 hnd none
    have h5 : P.flatten.countP Option.isNone = P.flatten.count none := by
      rw [List.count]
      refine List.countP_congr fun x _ => ?_
      cases x <;> simp
    omega
  have h6 := List.length_eq_countP_add_countP (l := P.flatten) Option.isSome
  have h7 : P.flatten.countP (fun x => decide (¬ x.isSome = true)) =
      P.flatten.countP Option.isNone := List.countP_congr fun x _ => by cases x <;> simp
  omega

end Thomasse
