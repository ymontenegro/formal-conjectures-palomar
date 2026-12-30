/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.Assembly
public import LacunaryHyperbolicCone.CayleyCells

@[expose] public section

/-!
# The two descriptions of `H`

`HR R` is a `PresentedGroup`, and `HH hR` is the group of the graphical presentation. They are
canonically isomorphic, and the lengths `P.wordLength` and `CellGeometry.len` agree.
-/
noncomputable section
namespace LacunaryHyperbolic

open Relators Assembly CellGeometry Group
namespace Bridge
variable {R : ℕ → Word} (hR : ClassicalData R)

/-- Projection from the free group to `HH`. -/
def pr : FreeGroup (Fin 2) →* HH hR := (Pres R hR).mkQuot

theorem ev_mk (w : Word) : ev (sg hR) w = pr hR (FreeGroup.mk w) := by
  rw [ev_eq, Group.GraphicalPresentation.evalGroup_def, evalWord_mk]; rfl

theorem pr_rel (n : ℕ) : pr hR (FreeGroup.mk (R n)) = 1 := by
  have hv := (cells hR).fw_ev (1, n) (0 : ZMod (rho R n)) (rho R n)
  have hw : (cells hR).fw (1, n) (0 : ZMod (rho R n)) (rho R n) = R n := fw_rel hR (1, n)
  rw [hw] at hv
  have h0 : (0 : ZMod (rho R n)) + ((rho R n : ℕ) : ZMod (rho R n)) = 0 := by simp
  have hv' : cv hR (1, n) 0 * ev (sg hR) (R n) = cv hR (1, n) 0 :=
    hv.trans (congrArg (cv hR (1, n)) h0)
  rw [← ev_mk]
  simpa using hv'

/-- Evaluation in `HR R`. -/
def evh (R : ℕ → Word) (w : Word) : HR R := PresentedGroup.mk (hrels R) (FreeGroup.mk w)

theorem evh_append (u v : Word) : evh R (u ++ v) = evh R u * evh R v := by
  rw [evh, ← FreeGroup.mul_mk, map_mul]; rfl

theorem evh_nil : evh R [] = 1 := map_one _

theorem evh_flip (a : Letter) : evh R [flipLetter a] = (evh R [a])⁻¹ := by
  rw [evh, evh, ← map_inv, FreeGroup.inv_mk]; rfl

/-- Potential on the cycle `n`: prefix of the relator. -/
def pot (R : ℕ → Word) (n : ℕ) (i : ZMod (rho R n)) : HR R := evh R ((R n).take i.val)

include hR in
theorem pot_step (n : ℕ) (i : ZMod (rho R n)) :
    pot R n (i + 1) = pot R n i * evh R [el R n i] := by
  have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
  have : Fact (1 < rho R n) := ⟨by have := long hR n; omega⟩
  have hi : i.val < (R n).length := ZMod.val_lt i
  have hs : (R n).take (i.val + 1) = (R n).take i.val ++ [el R n i] := by
    rw [el, List.getD_eq_getElem _ _ hi, List.take_concat_get']
  rw [pot, pot, ← evh_append, ← hs]
  by_cases h : i.val + 1 < rho R n
  · rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt h]
  · have h1 : i.val + 1 = (R n).length := by have : rho R n = (R n).length := rfl; omega
    have h2 : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod (rho R n)) = 0 := by rw [h1]; exact ZMod.natCast_self _
      simpa using this
    rw [h2, h1, List.take_length, ZMod.val_zero, List.take_zero, evh_nil]
    exact (hrel_one R n).symm

include hR in
theorem pot_walk (n : ℕ) {L : ℕ} (p : Fin (L + 1) → ZMod (rho R n))
    (hp : Group.IsGraphWalk (cadj n) p) (k : ℕ) (hk : k ≤ L) :
    pot R n (p ⟨k, by omega⟩) = pot R n (p 0) * evh R ((Group.walkWord (clbl n) p).take k) := by
  induction k with
  | zero => simp [evh_nil]
  | succ k ih =>
    have hlen : k < (Group.walkWord (clbl n) p).length := by simpa using hk
    have hget : (Group.walkWord (clbl n) p)[k] =
        clbl n (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := by simp [Group.walkWord]
    rw [← List.take_concat_get' _ _ hlen, evh_append, ← mul_assoc, ← ih (by omega), hget]
    have h0 : cadj n (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := hp ⟨k, by omega⟩
    rcases h0 with h | h
    · rw [h, clbl_fwd, pot_step hR]
    · rw [h, clbl_bwd hR, pot_step hR, evh_flip, mul_inv_cancel_right]

/-- The two quotients have the same kernel. -/
theorem ker_pr : (pr hR).ker = Subgroup.normalClosure (hrels R) := by
  apply le_antisymm
  · have h : (pr hR).ker = Subgroup.normalClosure (Pres R hR).relatorWords :=
      QuotientGroup.ker_mk' _
    rw [h]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨n, L, p, hp, hc, rfl⟩
    rw [SetLike.mem_coe, ← PresentedGroup.mk_eq_one_iff]
    have := pot_walk hR n p hp L le_rfl
    rw [show (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L from rfl, ← hc,
      List.take_of_length_le (by simp)] at this
    have h1 := (mul_left_cancel ((mul_one _).trans this)).symm
    rw [evalWord_mk]; exact h1
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨n, rfl⟩
    exact pr_rel hR n

/-- The canonical isomorphism. -/
def iso : HR R ≃* HH hR := QuotientGroup.quotientMulEquivOfEq
  (by rw [← ker_pr hR]; exact QuotientGroup.ker_mk' _)

theorem iso_evh (w : Word) : iso hR (evh R w) = ev (sg hR) w := by rw [ev_mk]; rfl

theorem wordProd_eq (S : Set (FreeGroup (Fin 2))) (w : Word) :
    (pgen S).wordProd w = PresentedGroup.mk S (FreeGroup.mk w) := by
  have h : (pgen S).lift = PresentedGroup.mk S := by ext i; simp [pgen, PresentedGroup.of]
  exact congrArg (fun f : FreeGroup (Fin 2) →* PresentedGroup S ↦ f (FreeGroup.mk w)) h

/-- The two word lengths agree. -/
theorem wordLength_eq (x : HR R) : (pgen (hrels R)).wordLength x = len (sg hR) (iso hR x) := by
  apply le_antisymm
  · obtain ⟨w, hw, -, hl⟩ := exists_geo (hgen hR) (iso hR x)
    rw [← hl, Group.Generators.wordLength_le_iff]
    refine ⟨w, le_rfl, ?_⟩
    rw [wordProd_eq]
    apply (iso hR).injective
    rw [← hw, ← iso_evh]; rfl
  · obtain ⟨w, hw, rfl⟩ := (pgen (hrels R)).exists_isGeodesic x
    rw [hw.eq, wordProd_eq]
    have := len_le (sg hR) w
    rwa [← iso_evh] at this

end Bridge

end LacunaryHyperbolic
