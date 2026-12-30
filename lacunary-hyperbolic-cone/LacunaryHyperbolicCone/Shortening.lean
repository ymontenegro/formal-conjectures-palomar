/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.WeightedArea

@[expose] public section

/-!
# Lengths of periodic words in the central extension

This is Lemma 5.10 of Ol'shanskii, Osin and Sapir for a classical C'(1/24) family, with constant
`8`. The proof uses the charges modulo `k n` and the convexity of the relator, and completes a
periodic word to the nearest power of the relator.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace CellGeometry
open Relators Charges Group

variable {R : ℕ → Word} (hR : ClassicalData R) (k : ℕ → ℕ)

/-- The projection F → G. -/
def pg (R : ℕ → Word) (k : ℕ → ℕ) : FreeGroup (Fin 2) →* PresentedGroup (rels R k) :=
  PresentedGroup.mk (rels R k)

theorem rels_certified : Subgroup.normalClosure (rels R k) ≤
    certified (fun i ↦ FreeGroup.mk (R i)) k := by
  apply Subgroup.normalClosure_le_normal
  rintro x (⟨n, rfl⟩ | ⟨n, g, rfl⟩)
  · exact centralRelations_certified _ k (.inl ⟨n, rfl⟩)
  · exact centralRelations_certified _ k (.inr ⟨n, _, rfl⟩)

theorem pg_eq_one {g : FreeGroup (Fin 2)} (h : pg R k g = 1) :
    ∃ w : Cells (FreeGroup (Fin 2)), bd (R := R) w = g ∧ Divisible k w :=
  rels_certified k ((QuotientGroup.eq_one_iff g).mp h)

/-- The relators are central in G. -/
theorem pg_central (n : ℕ) (g : FreeGroup (Fin 2)) :
    Commute (pg R k (FreeGroup.mk (R n))) (pg R k g) := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of x =>
    have h : pg R k (FreeGroup.mk (R n) * FreeGroup.of x *
        (FreeGroup.mk (R n))⁻¹ * (FreeGroup.of x)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (.inr ⟨n, x, rfl⟩))
    simp only [map_mul, map_inv] at h
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h
  | inv_of x h => rw [map_inv]; exact h.inv_right
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb

include hR in
/-- A word that represents `Rₙ^q` in G, with `2q ≤ kₙ`, is long. -/
theorem power_long (n q : ℕ) (hq : 2 * q ≤ k n) (V : Word)
    (h : pg R k (FreeGroup.mk V) = pg R k (FreeGroup.mk (R n)) ^ q) :
    10 * (q * rho R n) ≤ 24 * V.length := by
  obtain ⟨w, hw, hd⟩ := pg_eq_one k (g := FreeGroup.mk V * (FreeGroup.mk (R n) ^ q)⁻¹)
    (by rw [map_mul, map_inv, map_pow, h, mul_inv_cancel])
  let w' : Cells (FreeGroup (Fin 2)) := w * FreeGroup.of (1, n) ^ q
  have hw' : bd (R := R) w' = FreeGroup.mk V := by
    have : bd (R := R) (FreeGroup.of (1, n)) = FreeGroup.mk (R n) := by simp [bd, boundary]
    rw [map_mul, map_pow, this, hw, inv_mul_cancel_right]
  have hc := charge_le hR n w' V hw'
  have hq' : (charge n w').toAdd = (charge n w).toAdd + q := by
    simp [w', charge]
  obtain ⟨m, hm⟩ := hd n
  rw [hq', hm] at hc
  have habs : (q : ℤ) ≤ |(k n : ℤ) * m + q| := by
    have hq2 : 2 * (q : ℤ) ≤ k n := by exact_mod_cast hq
    have hk0 : (0 : ℤ) ≤ k n := Nat.cast_nonneg _
    rcases le_or_gt 0 m with h0 | h0
    · exact (le_add_of_nonneg_left (mul_nonneg hk0 h0)).trans (le_abs_self _)
    · refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg (α := ℤ) (rho R n))
  have hfin : (10 : ℤ) * (q * rho R n) ≤ 24 * V.length := by linarith
  exact_mod_cast hfin

/-- The word of `m` letters of the cyclic relator `n` from the position `i`. -/
def per (n : ℕ) (i : ZMod (rho R n)) (m : ℕ) : Word :=
  (cells hR).fw ((1, n) : HH hR × ℕ) i m

theorem per_length (n i m) : (per hR n i m).length = m := (cells hR).fw_length _ _ _

theorem mk_per_zero (n i) : FreeGroup.mk (per hR n i 0) = 1 := rfl

theorem per_rel (n) : per hR n 0 (rho R n) = R n := fw_rel hR (1, n)

theorem fw_add {G S : Type} [Group G] {s : S → G} (K : CellSystem s) (c : K.I) (i) (a b : ℕ) :
    K.fw c i (a + b) = K.fw c i a ++ K.fw c (i + a) b := by
  induction a generalizing i with
  | zero => simp [CellSystem.fw]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring]
    simp only [CellSystem.fw, List.cons_append]
    rw [ih, show i + 1 + (a : ZMod (K.ρ c)) = i + ((a + 1 : ℕ) : ZMod (K.ρ c)) by push_cast; ring]

theorem per_add (n) (i : ZMod (rho R n)) (a b : ℕ) :
    per hR n i (a + b) = per hR n i a ++ per hR n (i + a) b :=
  fw_add (cells hR) ((1, n) : HH hR × ℕ) i a b

theorem per_shift (n) (i : ZMod (rho R n)) (b : ℕ) :
    per hR n i (rho R n + b) = per hR n i (rho R n) ++ per hR n i b := by
  rw [per_add]; simp

theorem flatten_eq (n : ℕ) (q : ℕ) :
    (List.replicate q (R n)).flatten = per hR n 0 (q * rho R n) := by
  induction q with
  | zero => simp [per, CellSystem.fw]
  | succ q ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show (q + 1) * rho R n =
      rho R n + q * rho R n by ring, per_shift, per_rel]

/-- One turn from any position represents `Rₙ` in G. -/
theorem pg_turn (n) (i : ZMod (rho R n)) :
    pg R k (FreeGroup.mk (per hR n i (rho R n))) = pg R k (FreeGroup.mk (R n)) := by
  have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
  have h1 := per_add hR n 0 i.val (rho R n)
  have h2 := per_shift hR n 0 i.val
  rw [zero_add, ZMod.natCast_zmod_val] at h1
  rw [add_comm, h1, per_rel] at h2
  have h3 := congrArg (fun w ↦ pg R k (FreeGroup.mk w)) h2
  simp only [← FreeGroup.mul_mk, map_mul] at h3
  rw [(pg_central k n _).eq] at h3
  exact mul_left_cancel h3

theorem pg_turns (n) (i : ZMod (rho R n)) (q b : ℕ) :
    pg R k (FreeGroup.mk (per hR n i (q * rho R n + b))) =
      pg R k (FreeGroup.mk (R n)) ^ q * pg R k (FreeGroup.mk (per hR n i b)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * rho R n + b = rho R n + (q * rho R n + b) by ring, per_shift,
      ← FreeGroup.mul_mk, map_mul, pg_turn, ih, pow_succ', mul_assoc]

/-- Equality in G implies equality in H. -/
theorem pr_of_pg {x y : FreeGroup (Fin 2)} (h : pg R k x = pg R k y) : pr hR x = pr hR y := by
  obtain ⟨w, hw, -⟩ := pg_eq_one k (g := x * y⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
  have := pr_bd hR w
  rw [hw, map_mul, map_inv, mul_inv_eq_one] at this
  exact this

/-- An arc of at most half a turn is geodesic in H. -/
theorem per_len (n) (i : ZMod (rho R n)) (t : ℕ) (ht : 2 * t ≤ rho R n) :
    len (sg hR) (pr hR (FreeGroup.mk (per hR n i t))) = t := by
  have h1 : cv hR (1, n) i * ev (sg hR) (per hR n i t) = cv hR (1, n) (i + t) :=
    (cells hR).fw_ev ((1, n) : HH hR × ℕ) i t
  have h2 := cv_dist hR (1, n) i (i + t)
  rw [← h1, inv_mul_cancel_left] at h2
  have h3 : pr hR (FreeGroup.mk (per hR n i t)) = ev (sg hR) (per hR n i t) := by
    rw [← ev_toWord]; exact ev_mk _ FreeGroup.mk_toWord
  have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
  rw [h3, h2, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half
    (by change t ≤ rho R n / 2; omega)]
  exact Int.natAbs_natCast t

theorem len_pr_le (V : Word) : len (sg hR) (pr hR (FreeGroup.mk V)) ≤ V.length := by
  rw [← ev_toWord, ev_mk (sg hR) (FreeGroup.mk_toWord (x := FreeGroup.mk V))]
  exact len_le _ V

theorem pr_turns (n) (i : ZMod (rho R n)) (q : ℕ) :
    pr hR (FreeGroup.mk (per hR n i (q * rho R n))) = 1 := by
  have h := pr_of_pg hR (fun _ ↦ 0) (x := FreeGroup.mk (per hR n i (q * rho R n)))
    (y := FreeGroup.mk (R n) ^ q) (by
      have := pg_turns hR (fun _ ↦ 0) n i q 0
      rw [add_zero] at this
      rw [this, map_pow, mk_per_zero, map_one, mul_one])
  rw [h, map_pow, pr_rel, one_pow]

end CellGeometry

namespace Shortening
open Relators CellGeometry

/-- Lemma 5.10 for a classical C'(1/24) family: a subword of `Rₙ^{kₙ}` of at most half its length
is at most `8` times as long as any word with the same value in G. -/
theorem length_le_of_periodic (R : ℕ → Word) (k : ℕ → ℕ)
    (hR : ClassicalData R) (_hk : ∀ n, 2 ≤ k n)
    (n : ℕ) (U : Word)
    (hU : ∃ a b : Word, (List.replicate (k n) (R n)).flatten = a ++ U ++ b)
    (hhalf : 2 * U.length ≤ k n * (R n).length) :
    ∀ V : Word, eval R k U = eval R k V → U.length ≤ 8 * V.length := by
  intro V hV
  have hV : pg R k (FreeGroup.mk U) = pg R k (FreeGroup.mk V) := hV
  obtain ⟨a, b, hab⟩ := hU
  have hρ : 0 < rho R n := pos hR n
  -- U is a periodic arc
  have hUp : U = per hR n (a.length : ZMod (rho R n)) U.length := by
    have hl := congrArg List.length hab
    rw [flatten_eq hR, per_length] at hl
    simp only [List.length_append] at hl
    rw [flatten_eq hR, hl, add_assoc, per_add, per_add, List.append_assoc] at hab
    have h1 := (List.append_inj hab (per_length hR _ _ _)).2
    have h2 := (List.append_inj h1 (per_length hR _ _ _)).1
    simpa using h2.symm
  set i : ZMod (rho R n) := (a.length : ZMod (rho R n))
  set q := U.length / rho R n
  set t := U.length % rho R n
  have hL : U.length = q * rho R n + t := (Nat.div_add_mod' _ _).symm
  have ht : t < rho R n := Nat.mod_lt _ hρ
  have hhalf' : 2 * U.length ≤ k n * rho R n := hhalf
  by_cases h2 : 2 * t ≤ rho R n
  · -- lower power
    have hu : pg R k (FreeGroup.mk V) =
        pg R k (FreeGroup.mk (R n)) ^ q * pg R k (FreeGroup.mk (per hR n i t)) := by
      rw [← hV, hUp, hL]; exact pg_turns hR k n i q t
    have htV : t ≤ V.length := by
      have h3 : pr hR (FreeGroup.mk V) = pr hR (FreeGroup.mk (per hR n i t)) := by
        have := pr_of_pg hR k (x := FreeGroup.mk V)
          (y := FreeGroup.mk (R n) ^ q * FreeGroup.mk (per hR n i t))
          (by rw [hu, map_mul, map_pow])
        rw [this, map_mul, map_pow, pr_rel, one_pow, one_mul]
      have := len_pr_le hR V
      rwa [h3, per_len hR n i t h2] at this
    have hq : 2 * q ≤ k n := by
      refine Nat.le_of_mul_le_mul_right ?_ hρ
      calc 2 * q * rho R n = 2 * (q * rho R n) := by ring
        _ ≤ k n * rho R n := by omega
    have := power_long hR k n q hq (V ++ FreeGroup.invRev (per hR n i t)) (by
      rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv, hu, mul_inv_cancel_right])
    rw [List.length_append, FreeGroup.invRev_length, per_length] at this
    omega
  · -- upper power
    set d := rho R n - t
    have hfull : U.length + d = (q + 1) * rho R n := by
      rw [add_mul, one_mul]; omega
    have hcat : per hR n i ((q + 1) * rho R n) = U ++ per hR n (i + U.length) d := by
      rw [← hfull, per_add, ← hUp]
    have hdV : d ≤ V.length := by
      have h3 := pr_turns hR n i (q + 1)
      rw [hcat, ← FreeGroup.mul_mk, map_mul, pr_of_pg hR k hV] at h3
      have h4 := per_len hR n (i + U.length) d (by omega)
      rw [eq_inv_of_mul_eq_one_right h3, len_inv (hgen hR)] at h4
      exact h4 ▸ len_pr_le hR V
    have hq : 2 * (q + 1) ≤ k n := by
      by_contra hlt
      have h3 : k n + 1 ≤ 2 * (q + 1) := by omega
      have h4 := Nat.mul_le_mul_right (rho R n) h3
      have h5 : 2 * (q + 1) * rho R n = 2 * (U.length + d) := by rw [hfull]; ring
      rw [h5, add_mul, one_mul] at h4
      omega
    have := power_long hR k n (q + 1) hq (V ++ per hR n (i + U.length) d) (by
      rw [← FreeGroup.mul_mk, map_mul, ← hV, ← map_mul, FreeGroup.mul_mk, ← hcat]
      have := pg_turns hR k n i (q + 1) 0
      rw [add_zero] at this
      rw [this, mk_per_zero, map_one, mul_one])
    rw [List.length_append, per_length, ← hfull] at this
    omega

end Shortening

end LacunaryHyperbolic
