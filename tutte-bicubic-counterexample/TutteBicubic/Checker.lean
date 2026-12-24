/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Nat.Bitwise
public import TutteBicubic.Graph

/-! # A checker for refutations by unit propagation (RUP)

The literal `2 * i` says that edge `i` is in the cycle, and `2 * i + 1` that it is not. A clause is the
bit mask of its literals. -/

@[expose] public section

namespace EllinghamHorton

/-- Truth of a literal under the valuation `x`. -/
def LitTrue (x : Nat → Prop) (l : Nat) : Prop := if l % 2 = 0 then x (l / 2) else ¬ x (l / 2)

/-- The clause `C` holds under `x`. -/
def Holds (x : Nat → Prop) (C : Nat) : Prop := ∃ l, C.testBit l = true ∧ LitTrue x l

theorem not_holds_zero (x : Nat → Prop) : ¬ Holds x 0 := by
  rintro ⟨l, h, -⟩
  simp at h

theorem LitTrue.neg {x : Nat → Prop} {l : Nat} (h : LitTrue x l) : ¬ LitTrue x (l ^^^ 1) := by
  have h2 : (l ^^^ 1) / 2 = l / 2 := by
    rw [Nat.xor_div_two]; simp
  have h1 : (l ^^^ 1) % 2 = (l + 1) % 2 := by
    rw [Nat.xor_mod_two_eq]
  unfold LitTrue at *
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one l with h0 | h0
  · rw [ite_eq_left h0] at h
    rw [ite_eq_right (by omega)]
    exact not_not.2 h
  · rw [ite_eq_right (by omega)] at h
    rw [ite_eq_left (by omega)]
    exact h

theorem Holds.mono {x : Nat → Prop} {C D : Nat} (h : C ||| D = D) (hC : Holds x C) : Holds x D := by
  obtain ⟨l, hl, hx⟩ := hC
  refine ⟨l, ?_, hx⟩
  rw [← h, Nat.testBit_or, hl, Bool.true_or]

theorem Holds.or_bit {x : Nat → Prop} {C l : Nat} (h : Holds x (C ||| 2 ^ l)) :
    Holds x C ∨ LitTrue x l := by
  obtain ⟨m, hm, hx⟩ := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hm
  rcases hm with hm | hm
  · exact Or.inl ⟨m, hm, hx⟩
  · have : l = m := by simpa using hm
    exact Or.inr (this ▸ hx)

/-- Clause number `i`. -/
def clause (db : List (List Nat)) (i : Nat) : Nat := (db.getD (i / 32) []).getD (i % 32) 0

/-- Checks the derivation of clause `k`; `F` collects the literals assumed false. -/
def derives (db : List (List Nat)) (k : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (i, l) :: r, F =>
    Nat.blt i k && (Nat.beq (clause db i ||| F) F ||
      (Nat.beq (clause db i ||| (F ||| 2 ^ l)) (F ||| 2 ^ l) && derives db k r (F ||| 2 ^ (l ^^^ 1))))

theorem derives_sound {x : Nat → Prop} {db : List (List Nat)} {k : Nat}
    (H : ∀ i < k, Holds x (clause db i)) :
    ∀ (r : List (Nat × Nat)) (F : Nat), derives db k r F = true → Holds x F
  | [], _, h => by simp [derives] at h
  | (i, l) :: r, F, h => by
    simp only [derives, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨hi, h | ⟨h, hr⟩⟩ := h
    · exact (H i hi).mono h
    · rcases ((H i hi).mono h).or_bit with h' | h'
      · exact h'
      · rcases (derives_sound H r _ hr).or_bit with h'' | h''
        · exact h''
        · exact absurd h'' h'.neg

/-- Checks consecutive derived clauses starting at number `k`. -/
def checkLemmas (db : List (List Nat)) : List (List (Nat × Nat)) → Nat → Bool
  | [], _ => true
  | r :: rs, k => derives db k r (clause db k) && checkLemmas db rs (k + 1)

theorem checkLemmas_sound {x : Nat → Prop} {db : List (List Nat)} :
    ∀ (rs : List (List (Nat × Nat))) (k : Nat), (∀ i < k, Holds x (clause db i)) →
      checkLemmas db rs k = true → ∀ i < k + rs.length, Holds x (clause db i)
  | [], _, H, _ => H
  | r :: rs, k, H, h => by
    simp only [checkLemmas, Bool.and_eq_true] at h
    have := checkLemmas_sound rs (k + 1) (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact H i hi
      · exact derives_sound H r _ h.1) h.2
    intro i hi
    exact this i (by simp only [List.length_cons] at hi; omega)

/-- Origin of a base clause: a vertex `v` and which of its four clauses, or the edge boundary of the
vertex set with mask `S`, which contains `0` and omits `w`. -/
inductive Origin
  | vertex (v n : Nat)
  | cut (S w : Nat)

/-- Mask of the boundary edges of `S`; the head of the list is edge `i`. -/
def boundary (S : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: es, i => (if S.testBit e.1 = S.testBit e.2 then 0 else 2 ^ (2 * i)) ||| boundary S es (i + 1)

/-- A vertex clause: two edges cannot both be missing, nor all three be present. -/
def vertexClause (n i j k : Nat) : Nat :=
  match n with
  | 0 => 2 ^ (2 * i) ||| 2 ^ (2 * j)
  | 1 => 2 ^ (2 * j) ||| 2 ^ (2 * k)
  | 2 => 2 ^ (2 * i) ||| 2 ^ (2 * k)
  | _ => 2 ^ (2 * i + 1) ||| (2 ^ (2 * j + 1) ||| 2 ^ (2 * k + 1))

/-- `C` is the base clause declared by `o`. -/
def isBase (C : Nat) : Origin → Bool
  | .vertex v n => Nat.blt v 54 && match nbrs v with
    | [(_, i), (_, j), (_, k)] => Nat.beq C (vertexClause n i j k)
    | _ => false
  | .cut S w => S.testBit 0 && Nat.blt w 54 && !S.testBit w && Nat.beq C (boundary S edges 0)

/-- Checks the base clauses. -/
def checkBase (db : List (List Nat)) : List Origin → Nat → Bool
  | [], _ => true
  | o :: os, k => isBase (clause db k) o && checkBase db os (k + 1)

theorem checkBase_sound {x : Nat → Prop} {db : List (List Nat)}
    (H : ∀ C o, isBase C o = true → Holds x C) :
    ∀ (os : List Origin) (k : Nat), checkBase db os k = true →
      ∀ i, k ≤ i → i < k + os.length → Holds x (clause db i)
  | [], _, _, i, h1, h2 => by simp at h2; omega
  | o :: os, k, h, i, h1, h2 => by
    simp only [checkBase, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact H _ _ h.1
    · exact checkBase_sound H os (k + 1) h.2 i h1 (by simp only [List.length_cons] at h2; omega)

theorem testBit_boundary (S : Nat) : ∀ (es : List (Nat × Nat)) (i m : Nat) (h : m < es.length),
    S.testBit es[m].1 ≠ S.testBit es[m].2 → (boundary S es i).testBit (2 * (i + m)) = true
  | [], _, _, h, _ => by simp at h
  | e :: es, i, 0, _, hs => by
    simp only [List.getElem_cons_zero] at hs
    simp [boundary, hs]
  | e :: es, i, m + 1, h, hs => by
    have := testBit_boundary S es (i + 1) m (by simpa using h) (by simpa using hs)
    rw [boundary, Nat.testBit_or, show i + (m + 1) = i + 1 + m by omega, this, Bool.or_true]

end EllinghamHorton
