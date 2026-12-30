/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.SmallCancellation.RelatorConvex
public import LacunaryHyperbolicCone.Relators

@[expose] public section

/-!
# The graphical presentation of a classical C'(1/24) family

Each relator is a cycle with trivial symmetry group. For this reason `smallCanc` uses all of
`ClassicalData`, including the absence of repeated relators and of proper powers. The notion of
graphical presentation comes from the adapted files in `SmallCancellation`.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace CellGeometry
open Group Relators

abbrev Letter := Fin 2 × Bool

variable (R : ℕ → Word)

abbrev rho (n : ℕ) : ℕ := (R n).length

/-- Letter `i` of the cyclic relator `n`. -/
def el (n : ℕ) (i : ZMod (rho R n)) : Letter := (R n).getD i.val default

/-- Letter `k` when walking along the cycle from `i`, forwards or backwards. -/
def lw (n : ℕ) (b : Bool) (i : ZMod (rho R n)) (k : ℕ) : Letter :=
  if b then el R n (i + k) else flipLetter (el R n (i - 1 - k))

variable {R}

theorem rot_get (n r k : ℕ) (hk : k < ((R n).rotate r).length) :
    ((R n).rotate r)[k] = el R n ((r : ℕ) + (k : ℕ)) := by
  have hk' : k < (R n).length := by simpa using hk
  rw [List.getElem_rotate, el, ← Nat.cast_add, ZMod.val_natCast,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  congr 2; omega

theorem pos (hR : ClassicalData R) (n : ℕ) : 0 < rho R n := (hR.1 n).1

/-- Rotation index corresponding to an oriented starting point. -/
def rotIdx (n : ℕ) (b : Bool) (i : ZMod (rho R n)) : ℕ := if b then i.val else (-i).val

theorem oriented_get (hR : ClassicalData R) (n : ℕ) (b : Bool) (i : ZMod (rho R n)) (k : ℕ)
    (hk : k < ((oriented (R n) b).rotate (rotIdx n b i)).length) :
    ((oriented (R n) b).rotate (rotIdx n b i))[k] = lw R n b i k := by
  have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
  cases b with
  | true =>
    simp only [oriented, rotIdx, ite_true, lw] at hk ⊢
    rw [rot_get]; simp
  | false =>
    have hk' : k < (R n).length := by simpa [oriented] using hk
    have hm : (k + (-i).val) % (R n).length < (R n).length := Nat.mod_lt _ (by omega)
    have hinv : ∀ j (hj : j < (FreeGroup.invRev (R n)).length),
        (FreeGroup.invRev (R n))[j] =
          flipLetter ((R n)[(R n).length - 1 - j]'(by
            rw [FreeGroup.invRev_length] at hj; omega)) := by
      intro j hj
      simp [FreeGroup.invRev, flipLetter]
    simp only [oriented, rotIdx, Bool.false_eq_true, ite_false, lw]
    rw [List.getElem_rotate, hinv]
    simp only [FreeGroup.invRev_length]
    congr 1
    rw [el, List.getD_eq_getElem _ _ (ZMod.val_lt _)]
    congr 1
    have hcast : (((R n).length - 1 - (k + (-i).val) % (R n).length : ℕ) : ZMod (rho R n)) =
        i - 1 - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have : (((k + (-i).val) % (R n).length : ℕ) : ZMod (rho R n)) = k + -i := by
        rw [ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.natCast_self]; push_cast; ring
    have hv : (((R n).length - 1 - (k + (-i).val) % (R n).length : ℕ) : ZMod (rho R n)).val =
        (R n).length - 1 - (k + (-i).val) % (R n).length :=
      ZMod.val_cast_of_lt (by change _ < (R n).length; omega)
    rw [← hcast, hv]

/-- The C'(1/24) condition in terms of cyclic letters. -/
theorem window (hR : ClassicalData R) (n m : ℕ) (b c : Bool)
    (i : ZMod (rho R n)) (j : ZMod (rho R m)) (L : ℕ)
    (hne : (n, b, i.val) ≠ (m, c, j.val)) (hL : L ≤ rho R n) (hL' : L ≤ rho R m)
    (h : ∀ k < L, lw R n b i k = lw R m c j k) : 24 * L < rho R n := by
  have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
  have : NeZero (rho R m) := ⟨(pos hR m).ne'⟩
  have olen : ∀ q (b : Bool), (oriented (R q) b).length = rho R q := by
    intro q b; cases b <;> simp [oriented]
  let u := (oriented (R n) b).rotate (rotIdx n b i)
  let v := (oriented (R m) c).rotate (rotIdx m c j)
  have hu : u.length = rho R n := by simp [u, olen]
  have hv : v.length = rho R m := by simp [v, olen]
  have huv : u.take L = v.take L := by
    refine List.ext_getElem (by simp [hu, hv, hL, hL']) fun k h1 h2 ↦ ?_
    rw [List.getElem_take, List.getElem_take, oriented_get hR, oriented_get hR]
    exact h k (by simp at h1; omega)
  have hidx : ∀ q (b : Bool) (i : ZMod (rho R q)), rotIdx q b i < (R q).length := by
    intro q b i
    have : NeZero (rho R q) := ⟨(pos hR q).ne'⟩
    unfold rotIdx; split_ifs <;> exact ZMod.val_lt _
  have := hR.2 n m b c (rotIdx n b i) (rotIdx m c j) (hidx _ _ _) (hidx _ _ _) (by
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    apply hne
    have : i = j := by
      cases b <;> simp only [rotIdx, Bool.false_eq_true, ite_true, ite_false] at he
      · exact neg_injective (ZMod.val_injective _ he)
      · exact ZMod.val_injective _ he
    rw [this]) (u.take L) (List.take_prefix _ _) (huv ▸ List.take_prefix _ _)
  simpa [hu, hL] using this

theorem lw_true_zero (n) (i : ZMod (rho R n)) : lw R n true i 0 = el R n i := by simp [lw]
theorem lw_false_zero (n) (i : ZMod (rho R n)) :
    lw R n false (i + 1) 0 = flipLetter (el R n i) := by simp [lw]

theorem el_red (hR : ClassicalData R) (n : ℕ) (i : ZMod (rho R n)) :
    el R n (i + 1) ≠ flipLetter (el R n i) := by
  have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
  by_cases h1 : rho R n = 1
  · have : i + 1 = i := by
      apply ZMod.val_injective
      have h2 := ZMod.val_lt i; have h3 := ZMod.val_lt (i + 1); omega
    rw [this]; exact (flipLetter_ne _).symm
  · have hp : 0 < (R n).length := pos hR n
    have h1 : (R n).length ≠ 1 := h1
    have h2 : 1 < ((R n).rotate i.val).length := by rw [List.length_rotate]; omega
    have hred := (hR.1 n).2 i.val
    have hc := List.isChain_iff_getElem.mp hred 0 (by omega)
    rw [rot_get, rot_get] at hc
    simp only [Nat.cast_zero, add_zero, ZMod.natCast_zmod_val, zero_add, Nat.cast_one] at hc
    intro he
    rw [he] at hc
    have := hc rfl
    simp [flipLetter] at this

/-- Every relator has at least 25 letters, since the family is infinite and there are two
generators. -/
theorem long (hR : ClassicalData R) (n : ℕ) : 25 ≤ rho R n := by
  by_contra hlt
  have hp := pos hR
  -- another occurrence of the same signed letter would force ρₙ > 24
  have key : ∀ (m : ℕ), m ≠ n → ∀ j : ZMod (rho R m), (el R m j).1 ≠ (el R n 0).1 := by
    intro m hm j he
    have h1 : ∀ (c : Bool) (j' : ZMod (rho R m)), lw R n true 0 0 = lw R m c j' 0 → False := by
      intro c j' h
      have := window hR n m true c 0 j' 1 (by simp [Ne.symm hm]) (hp n) (hp m)
        (fun k hk ↦ by obtain rfl : k = 0 := by omega
                       exact h)
      omega
    by_cases hs : (el R m j).2 = (el R n 0).2
    · exact h1 true j (by rw [lw_true_zero, lw_true_zero]; exact (Prod.ext he hs).symm)
    · refine h1 false (j + 1) ?_
      rw [lw_true_zero, lw_false_zero]
      refine Prod.ext he.symm ?_
      simp only [flipLetter]
      revert hs; cases (el R m j).2 <;> cases (el R n 0).2 <;> simp
  have same : ∀ m m', m ≠ n → m' ≠ n → ∀ (j : ZMod (rho R m)) (j' : ZMod (rho R m')),
      (el R m j).1 = (el R m' j').1 := by
    intro m m' hm hm' j j'
    have h1 := key m hm j
    have h2 := key m' hm' j'
    omega
  have hm1 : n + 1 ≠ n := by omega
  have hm2 : n + 2 ≠ n := by omega
  -- two of the remaining relators share a letter, so they are long
  have hbig : 24 < rho R (n + 1) := by
    have hg := same (n + 1) (n + 2) hm1 hm2 0 0
    by_cases hs : (el R (n + 1) 0).2 = (el R (n + 2) 0).2
    · have := window hR (n + 1) (n + 2) true true 0 0 1 (by simp) (hp _) (hp _)
        (fun k hk ↦ by obtain rfl : k = 0 := by omega
                       rw [lw_true_zero, lw_true_zero]; exact Prod.ext hg hs)
      omega
    · have := window hR (n + 1) (n + 2) true false 0 (0 + 1) 1 (by simp) (hp _) (hp _)
        (fun k hk ↦ by obtain rfl : k = 0 := by omega
                       rw [lw_true_zero, lw_false_zero]
                       refine Prod.ext hg ?_
                       simp only [flipLetter]
                       revert hs
                       cases (el R (n + 1) 0).2 <;> cases (el R (n + 2) 0).2 <;> simp)
      omega
  have : NeZero (rho R (n + 1)) := ⟨by omega⟩
  have : Fact (1 < rho R (n + 1)) := ⟨by omega⟩
  have hconst : ∀ j : ZMod (rho R (n + 1)), el R (n + 1) (j + 1) = el R (n + 1) j := by
    intro j
    have hg := same (n + 1) (n + 1) hm1 hm1 (j + 1) j
    have hr := el_red hR (n + 1) j
    refine Prod.ext hg ?_
    by_contra hs
    apply hr
    refine Prod.ext hg ?_
    simp only [flipLetter]
    revert hs
    cases (el R (n + 1) (j + 1)).2 <;> cases (el R (n + 1) j).2 <;> simp
  have := window hR (n + 1) (n + 1) true true 0 1 (rho R (n + 1))
    (by simp [ZMod.val_one]) le_rfl le_rfl
    (fun k _ ↦ by
      simp only [lw, ite_true]
      rw [zero_add, show (1 : ZMod (rho R (n + 1))) + k = k + 1 from add_comm _ _, hconst])
  omega

theorem small_ne (hR : ClassicalData R) (n : ℕ) : (1 : ZMod (rho R n)) ≠ 0 ∧
    (2 : ZMod (rho R n)) ≠ 0 := by
  have h := long hR n
  constructor
  · intro h1
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 (rho R n)).mp (by simpa using h1))
    omega
  · intro h1
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 (rho R n)).mp (by simpa using h1))
    omega

def cadj (n : ℕ) (u v : ZMod (rho R n)) : Prop := v = u + 1 ∨ u = v + 1

def clbl (n : ℕ) (u v : ZMod (rho R n)) : Letter :=
  if v = u + 1 then el R n u else flipLetter (el R n v)

theorem clbl_fwd (n) (u : ZMod (rho R n)) : clbl n u (u + 1) = el R n u := by simp [clbl]

theorem clbl_bwd (hR : ClassicalData R) (n) (v : ZMod (rho R n)) :
    clbl n (v + 1) v = flipLetter (el R n v) := by
  rw [clbl, ite_eq_right]
  intro h
  apply (small_ne hR n).2
  have : v + 0 = v + 2 := by rw [add_zero]; nth_rewrite 1 [h]; ring
  exact (add_left_cancel this).symm

/-- A reduced walk in a cycle always advances in the same direction. -/
theorem monotone_walk (n : ℕ) {L : ℕ} (p : Fin (L + 1) → ZMod (rho R n))
    (hp : IsGraphWalk (cadj n) p) (hr : IsReducedWalk p) :
    ∃ b : Bool, ∀ k (hk : k ≤ L), p ⟨k, by omega⟩ = if b then p 0 + k else p 0 - k := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨true, fun k hk ↦ by obtain rfl : k = 0 := by omega
                               simp⟩
  have step : ∀ k (hk : k < L), cadj n (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) :=
    fun k hk ↦ hp ⟨k, hk⟩
  rcases step 0 hL with h0 | h0
  · refine ⟨true, fun k hk ↦ ?_⟩
    simp only [ite_true]
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    match k with
    | 0 => simp
    | 1 => rw [h0]; simp
    | k + 2 =>
      have h1 := ih k (by omega) (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      rcases step (k + 1) (by omega) with h | h
      · rw [h, h2]; push_cast; ring
      · exfalso
        apply hr k (by omega)
        rw [h2] at h
        rw [h1]
        have : p 0 + (k : ZMod (rho R n)) + 1 = p ⟨k + 1 + 1, by omega⟩ + 1 := by
          rw [← h]; push_cast; ring
        exact add_right_cancel this
  · refine ⟨false, fun k hk ↦ ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    match k with
    | 0 => simp
    | 1 => exact eq_sub_of_add_eq (by push_cast; exact h0.symm)
    | k + 2 =>
      have h1 := ih k (by omega) (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      rcases step (k + 1) (by omega) with h | h
      · exfalso
        apply hr k (by omega)
        rw [h1]
        refine Eq.trans ?_ h.symm
        rw [h2]; push_cast; ring
      · rw [h2] at h
        rw [eq_sub_of_add_eq h.symm]; push_cast; ring

theorem walk_letter (hR : ClassicalData R) (n : ℕ) {L : ℕ} (p : Fin (L + 1) → ZMod (rho R n))
    (b : Bool) (hb : ∀ k (hk : k ≤ L), p ⟨k, by omega⟩ = if b then p 0 + k else p 0 - k)
    (k : ℕ) (hk : k < L) :
    clbl n (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) = lw R n b (p 0) k := by
  rw [hb k (by omega), hb (k + 1) (by omega)]
  cases b
  · simp only [Bool.false_eq_true, ite_false, lw]
    rw [show p 0 - (k : ZMod (rho R n)) = (p 0 - ((k + 1 : ℕ) : ZMod (rho R n))) + 1 by
      push_cast; ring, clbl_bwd hR]
    congr 2; push_cast; ring
  · simp only [ite_true, lw]
    rw [show p 0 + ((k + 1 : ℕ) : ZMod (rho R n)) = p 0 + k + 1 by push_cast; ring, clbl_fwd]

/-- Graphical presentation with one cycle for each relator and trivial symmetries. -/
abbrev Pres (R : ℕ → Word) (hR : ClassicalData R) : GraphicalPresentation (Fin 2) where
  Rel := ℕ
  V n := ZMod (rho R n)
  fintypeV n := haveI : NeZero (rho R n) := ⟨(pos hR n).ne'⟩; ZMod.fintype _
  decEqV n := Classical.decEq _
  nonemptyV n := ⟨0⟩
  adj n := cadj n
  decAdj n := Classical.decRel _
  symm n u v h := h.symm
  irrefl n u h := by
    apply (small_ne hR n).1
    have : u + 0 = u + 1 := by rw [add_zero]; exact h.elim id id
    exact (add_left_cancel this).symm
  connected n u v := by
    have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
    have h : ∀ k : ℕ, Relation.ReflTransGen (cadj n) u (u + k) := by
      intro k
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih => exact ih.tail (.inl (by push_cast; ring))
    have := h (v - u).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  lbl n := clbl n
  lbl_symm n u v h := by
    rcases h with rfl | rfl
    · rw [clbl_fwd, clbl_bwd hR]
    · rw [clbl_fwd, clbl_bwd hR, flipLetter_flipLetter]
  folded n u v₁ v₂ h₁ h₂ h := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂
    · exact h₂.symm
    · subst h₂; rw [clbl_fwd, clbl_bwd hR] at h
      exact absurd h (el_red hR n v₂)
    · subst h₂; rw [clbl_fwd, clbl_bwd hR] at h
      exact absurd h.symm (el_red hR n v₁)
    · exact add_right_cancel h₂
  Deck _ := Unit
  act _ _ v := v
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_adj _ _ _ _ h := h
  act_lbl _ _ _ _ _ := rfl
  girth n := rho R n
  girth_pos n := pos hR n
  girth_le n L p hL hw hr hc := by
    obtain ⟨b, hb⟩ := monotone_walk n p hw hr
    have h := hb L le_rfl
    rw [show (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L from rfl, ← hc] at h
    have h0 : (L : ZMod (rho R n)) = 0 := by
      cases b
      · simpa using h.symm
      · simpa using h
    exact Nat.le_of_dvd hL ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  smallCancFactor := 24
  smallCanc n m L p₁ p₂ h₁ h₂ r₁ r₂ hw := by
    have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
    have : NeZero (rho R m) := ⟨(pos hR m).ne'⟩
    obtain ⟨b, hb⟩ := monotone_walk n p₁ h₁ r₁
    obtain ⟨c, hc⟩ := monotone_walk m p₂ h₂ r₂
    have hl : ∀ k < L, lw R n b (p₁ 0) k = lw R m c (p₂ 0) k := by
      intro k hk
      rw [← walk_letter hR n p₁ b hb k hk, ← walk_letter hR m p₂ c hc k hk]
      have h1 : k < (walkWord (clbl n) p₁).length := by simpa using hk
      have h2 : k < (walkWord (clbl m) p₂).length := by simpa using hk
      have : (walkWord (clbl n) p₁)[k] = (walkWord (clbl m) p₂)[k] := by simp only [hw]
      simpa [walkWord] using this
    by_cases he : (n, b, (p₁ 0).val) = (m, c, (p₂ 0).val)
    · left
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, he⟩ := he
      exact ⟨rfl, (), (ZMod.val_injective _ he).symm⟩
    · right
      set L' := min L (min (rho R n) (rho R m)) with hL'
      have w1 := window hR n m b c (p₁ 0) (p₂ 0) L' he (by omega) (by omega)
        (fun k hk ↦ hl k (by omega))
      have w2 := window hR m n c b (p₂ 0) (p₁ 0) L' (Ne.symm he) (by omega) (by omega)
        (fun k hk ↦ (hl k (by omega)).symm)
      show 24 * L < min (rho R n) (rho R m)
      omega

end CellGeometry

end LacunaryHyperbolic
