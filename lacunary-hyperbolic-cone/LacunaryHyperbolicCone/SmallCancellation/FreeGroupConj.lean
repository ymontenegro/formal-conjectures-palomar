/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Extracted from TauCetiProject/TauCeti, commit
addc90d241877d5c6b91cbe09b4d502bc85bd91c, files
TauCeti/GroupTheory/FreeGroup/Basic.lean
TauCeti/GroupTheory/FreeGroup/Reduce.lean
TauCeti/GroupTheory/FreeGroup/Conjugacy/Basic.lean

Changes: only 14 declarations are kept and gathered in one module, with imports adapted.
The text of the declarations is unmodified.
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Tactic.Group

/-!
# Conjugacy and cyclic rotation in free groups
-/

public section

namespace FreeGroup

variable {α : Type*}

/-- The first letter of the formal inverse of `w` is the inverse of the last letter of `w`. -/
@[simp]
theorem _root_.TauCeti.FreeGroup.head?_invRev {α : Type*} {w : List (α × Bool)} :
    (invRev w).head? = w.getLast?.map fun a ↦ (a.1, !a.2) := by
  simp [invRev, List.head?_reverse, List.getLast?_map]

/-- The inverse of a one-letter word is the inverse letter. -/
theorem inv_mk_singleton (w : α × Bool) : (mk [w])⁻¹ = mk [(w.1, !w.2)] := by
  simp [inv_mk, invRev]

/-- Reduced words representing the same element of a free group are equal. -/
theorem IsReduced.eq_of_mk_eq {u v : List (α × Bool)} (hu : IsReduced u) (hv : IsReduced v)
    (h : mk u = mk v) : u = v := by
  classical
  rw [← hu.reduce_eq, ← hv.reduce_eq, reduce.sound h]

/-- The formal inverse of a reduced word is reduced. -/
theorem IsReduced.invRev {w : List (α × Bool)} (hw : IsReduced w) :
    IsReduced (invRev w) := by
  classical
  have h := isReduced_toWord (x := mk (FreeGroup.invRev w))
  rwa [toWord_mk, reduce_invRev, hw.reduce_eq] at h

/-- If `w` and the nonempty word `u` are reduced, the last letter of `w` does not cancel against
the first letter of `u`, and the last letter of `u` does not cancel against the first letter of
`invRev w`, then `w ++ u ++ invRev w` is reduced. -/
theorem IsReduced.append_append_invRev {w u : List (α × Bool)} (hw : IsReduced w)
    (hu : IsReduced u) (hu₀ : u ≠ [])
    (hhead : ∀ a ∈ w.getLast?, (a.1, !a.2) ∉ u.head?)
    (hlast : ∀ a ∈ w.getLast?, a ∉ u.getLast?) :
    IsReduced (w ++ u ++ FreeGroup.invRev w) := by
  -- The only new adjacent pairs are (last letter of `w`, first letter of `u`) and
  -- (last letter of `u`, inverse of the last letter of `w`). In each, equal generators with
  -- unequal signs would make the second letter the inverse of the first.
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨hw, hu, ?_⟩, hw.invRev, ?_⟩
  · intro a ha b hb hab
    by_contra hne
    obtain rfl : b = (a.1, !a.2) := Prod.ext hab.symm (Bool.eq_not_of_ne (Ne.symm hne))
    exact hhead a ha hb
  · intro b hb c hc hbc
    rw [List.getLast?_append_of_ne_nil _ hu₀] at hb
    rw [TauCeti.FreeGroup.head?_invRev, Option.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    by_contra hne
    obtain rfl : b = a := Prod.ext hbc ((Bool.eq_not_of_ne hne).trans (Bool.not_not _))
    exact hlast b ha hb

namespace IsCyclicallyReduced

/-- Moving the first letter of a cyclically reduced word to its end gives a cyclically reduced
word. -/
private theorem append_singleton_of_cons {a : α × Bool} {L : List (α × Bool)}
    (h : IsCyclicallyReduced (a :: L)) : IsCyclicallyReduced (L ++ [a]) := by
  rcases L with _ | ⟨b, L⟩
  · simp
  obtain ⟨hred, hcyc⟩ := h
  rw [isReduced_cons_cons] at hred
  refine ⟨List.isChain_append.mpr ⟨hred.2, IsReduced.singleton, fun x hx y hy => ?_⟩,
    fun x hx y hy => ?_⟩
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hcyc x (by simpa [List.getLast?_cons] using hx) a rfl
  · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    simp only [List.getLast?_append, List.getLast?_singleton, Option.mem_def, Option.some_or,
      Option.some.injEq] at hx
    subst hx hy
    exact hred.1

end IsCyclicallyReduced

namespace IsCyclicallyReduced

/-- A rotation of a cyclically reduced word is cyclically reduced. -/
theorem rotate {L : List (α × Bool)} (h : IsCyclicallyReduced L) (n : ℕ) :
    IsCyclicallyReduced (L.rotate n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← List.rotate_rotate]
    rcases hL : L.rotate n with _ | ⟨a, L'⟩
    · simp
    · rw [hL] at ih
      simpa using append_singleton_of_cons ih

end IsCyclicallyReduced

/-- Cyclic reducedness is invariant under cyclic rotation. -/
theorem _root_.List.IsRotated.isCyclicallyReduced_iff {L L' : List (α × Bool)} (h : L ~r L') :
    IsCyclicallyReduced L ↔ IsCyclicallyReduced L' := by
  refine ⟨fun hL => ?_, fun hL' => ?_⟩
  · obtain ⟨n, rfl⟩ := h
    exact hL.rotate n
  · obtain ⟨n, rfl⟩ := h.symm
    exact hL'.rotate n

/-- Rotating a word is conjugation by the inverse of its initial segment. -/
theorem conj_mk_rotate (u : List (α × Bool)) (n : ℕ) :
    (mk (u.take (n % u.length)))⁻¹ * mk u * mk (u.take (n % u.length)) =
      mk (u.rotate n) := by
  let p := u.take (n % u.length)
  let q := u.drop (n % u.length)
  have hu : u = p ++ q := (List.take_append_drop _ _).symm
  have hv : u.rotate n = q ++ p := List.rotate_eq_drop_append_take_mod
  calc
    _ = (mk p)⁻¹ * (mk p * mk q) * mk p := by rw [mul_mk, ← hu]
    _ = mk q * mk p := by rw [inv_mul_cancel_left]
    _ = mk (u.rotate n) := by rw [hv, ← mul_mk]

/-- Two words related by a cyclic rotation represent conjugate elements of a free group.
The words need not be reduced. -/
theorem isConj_mk_of_isRotated {u v : List (α × Bool)} (h : u.IsRotated v) :
    IsConj (mk u) (mk v) := by
  obtain ⟨n, rfl⟩ := h
  exact isConj_iff.mpr ⟨(mk (u.take (n % u.length)))⁻¹,
    by simpa only [inv_inv] using conj_mk_rotate u n⟩

/-- A word of the form `w L w⁻¹` with `w` nonempty is not cyclically reduced: its first letter
cancels against its last. -/
theorem not_isCyclicallyReduced_append_append_invRev {w : List (α × Bool)} (hw : w ≠ [])
    (L : List (α × Bool)) : ¬IsCyclicallyReduced (w ++ L ++ invRev w) := by
  obtain ⟨f, w₁, rfl⟩ := List.exists_cons_of_ne_nil hw
  intro h
  have hlast : (f :: w₁ ++ L ++ invRev (f :: w₁)).getLast? = some (f.1, !f.2) := by
    rw [invRev_cons, ← List.append_assoc,
      show invRev [f] = [(f.1, !f.2)] by simp [invRev], List.getLast?_concat]
  simpa using h.2 _ hlast f (by simp)

/-- Conjugating a word by a letter `l` whose inverse starts it, or which ends it, gives a word that
is a rotation of the original. -/
private theorem exists_isRotated_mk_mul_mk_mul_inv_singleton {u : List (α × Bool)} {l : α × Bool}
    (h : u.head? = some (l.1, !l.2) ∨ u.getLast? = some l) :
    ∃ u', u ~r u' ∧ mk [l] * mk u * (mk [l])⁻¹ = mk u' := by
  rcases h with hhead | hlast
  · -- The first letter of `u` cancels against `l`: conjugating by `l` rotates `u` once.
    obtain ⟨u₁, rfl⟩ := List.head?_eq_some_iff.mp hhead
    refine ⟨u₁ ++ [(l.1, !l.2)], (List.isRotated_concat _ _).symm, ?_⟩
    have e₁ : mk ((l.1, !l.2) :: u₁) = (mk [l])⁻¹ * mk u₁ := by
      rw [inv_mk_singleton, mul_mk, List.singleton_append]
    have e₂ : mk (u₁ ++ [(l.1, !l.2)]) = mk u₁ * (mk [l])⁻¹ := by
      rw [inv_mk_singleton, mul_mk]
    rw [e₁, e₂]
    group
  · -- The last letter of `u` is `l`: conjugating by `l` rotates `u` back once.
    obtain ⟨u₀, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    refine ⟨l :: u₀, List.isRotated_concat _ _, ?_⟩
    have e : mk (l :: u₀) = mk [l] * mk u₀ := by
      rw [mul_mk, List.singleton_append]
    rw [e, ← mul_mk]
    group

/-- If conjugating the element of a cyclically reduced word `u` by the element of a reduced word
`w` gives the element of a cyclically reduced word `v`, then `u` and `v` are rotations of each
other. -/
private theorem isRotated_of_mk_mul_mk_mul_inv_eq {w u v : List (α × Bool)}
    (hw : IsReduced w) (hu : IsCyclicallyReduced u) (hv : IsCyclicallyReduced v)
    (h : mk w * mk u * (mk w)⁻¹ = mk v) : u ~r v := by
  -- Induct on `w` from the right. The last letter `l` of `w` either cancels against an end of
  -- `u`, and conjugating by `l` rotates `u`, or nothing cancels, and then `v` would be the reduced
  -- word `w u w⁻¹`, which is not cyclically reduced.
  induction w using List.reverseRecOn generalizing u with
  | nil =>
    rw [← one_eq_mk, one_mul, inv_one, mul_one] at h
    rw [hu.isReduced.eq_of_mk_eq hv.isReduced h]
  | append_singleton w l ih =>
    have hw' : IsReduced w := hw.infix ⟨[], [l], by simp⟩
    have hconj : mk w * (mk [l] * mk u * (mk [l])⁻¹) * (mk w)⁻¹ = mk v := by
      rw [← h, ← mul_mk]
      group
    rcases u.eq_nil_or_concat' with rfl | ⟨u₀, c, rfl⟩
    · rw [← one_eq_mk, mul_one, mul_inv_cancel, one_eq_mk] at h
      rw [IsReduced.nil.eq_of_mk_eq hv.isReduced h]
    by_cases hcancel : (u₀ ++ [c]).head? = some (l.1, !l.2) ∨ (u₀ ++ [c]).getLast? = some l
    · obtain ⟨u', hrot, hu'⟩ := exists_isRotated_mk_mul_mk_mul_inv_singleton hcancel
      refine hrot.trans (ih hw' (hrot.isCyclicallyReduced_iff.mp hu) ?_)
      rw [← hu']
      exact hconj
    obtain ⟨hhead, hlast'⟩ := not_or.mp hcancel
    have hlast : ¬c = l := fun hcl => hlast' (by simp [hcl])
    -- Nothing cancels, so the conjugate is the reduced word `w l u l⁻¹ w⁻¹`, which is not
    -- cyclically reduced.
    exfalso
    have hred : IsReduced (w ++ [l] ++ (u₀ ++ [c]) ++ invRev (w ++ [l])) :=
      hw.append_append_invRev hu.isReduced (by simp) (by simpa using hhead)
        (by simpa [eq_comm] using hlast)
    have hv' := hv.isReduced.eq_of_mk_eq hred <| by
      rw [← h, inv_mk, mul_mk, mul_mk]
    exact not_isCyclicallyReduced_append_append_invRev (by simp) (u₀ ++ [c]) (hv' ▸ hv)

/-- Two cyclically reduced words represent conjugate elements of a free group exactly when they
are cyclic rotations of each other. -/
theorem isConj_mk_iff_isRotated {u v : List (α × Bool)}
    (hu : IsCyclicallyReduced u) (hv : IsCyclicallyReduced v) :
    IsConj (mk u) (mk v) ↔ u ~r v := by
  classical
  refine ⟨fun h => ?_, isConj_mk_of_isRotated⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [← mk_toWord (x := g)] at hg
  exact isRotated_of_mk_mul_mk_mul_inv_eq isReduced_toWord hu hv hg

end FreeGroup
