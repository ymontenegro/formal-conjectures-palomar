/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoPointSets.Incidence
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Lines of an affine space, and extension with prescribed cardinals
-/

@[expose] public section

open Cardinal Set Module

universe u

namespace TwoPointSets.Proofs

variable {K V P : Type u} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

theorem direction_eq_span {W : Submodule K V} (hW : finrank K W = 1) {v : V} (hv : v ∈ W)
    (h0 : v ≠ 0) : W = K ∙ v := by
  refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨v, hv⟩ : W)
    (fun h => h0 (congrArg Subtype.val h))).1 hW ⟨w, hw⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

/-- Two lines with two distinct common points are equal. -/
theorem line_unique {L M : AffineSubspace K P} (hL : finrank K L.direction = 1)
    (hM : finrank K M.direction = 1) {p q : P} (hpq : p ≠ q) (hpL : p ∈ L) (hqL : q ∈ L)
    (hpM : p ∈ M) (hqM : q ∈ M) : L = M := by
  have h0 : q -ᵥ p ≠ 0 := vsub_ne_zero.2 hpq.symm
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨p, hpL, hpM⟩
  rw [direction_eq_span hL (AffineSubspace.vsub_mem_direction hqL hpL) h0,
    direction_eq_span hM (AffineSubspace.vsub_mem_direction hqM hpM) h0]

theorem line_nonempty {L : AffineSubspace K P} (hL : finrank K L.direction = 1) :
    (L : Set P).Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  intro h
  rw [AffineSubspace.coe_eq_bot_iff] at h
  rw [h, AffineSubspace.direction_bot, finrank_bot] at hL
  exact zero_ne_one hL

/-- Every line has at least as many points as the field. -/
theorem mk_le_mk_line {L : AffineSubspace K P} (hL : finrank K L.direction = 1) :
    #K ≤ #(L : Set P) := by
  obtain ⟨p, hp⟩ := line_nonempty hL
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 hL
  have hv0 : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  refine mk_le_of_injective (f := fun c : K => (⟨c • (v : V) +ᵥ p,
    AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem c v.2) hp⟩ : (L : Set P))) ?_
  intro a b h
  exact smul_left_injective K hv0 (vadd_right_cancel p (congrArg Subtype.val h))

/-- There are at most `#P * #P` lines. -/
theorem mk_lines_le [Infinite K] :
    #{L : AffineSubspace K P // finrank K L.direction = 1} ≤ #P * #P := by
  have h : ∀ L : {L : AffineSubspace K P // finrank K L.direction = 1},
      ∃ q : P × P, q.1 ≠ q.2 ∧ q.1 ∈ L.1 ∧ q.2 ∈ L.1 := by
    rintro ⟨L, hL⟩
    have : 2 ≤ #(L : Set P) :=
      ((ofNat_lt_aleph0 (n := 2)).le.trans (aleph0_le_mk K)).trans (mk_le_mk_line hL)
    obtain ⟨x, y, hxy⟩ := two_le_iff.1 this
    exact ⟨(x, y), fun h => hxy (Subtype.ext h), x.2, y.2⟩
  choose f h1 h2 h3 using h
  have := mk_le_of_injective (f := f) fun L M hLM => Subtype.ext
    (line_unique L.2 M.2 (h1 L) (h2 L) (h3 L) (hLM ▸ h2 M) (hLM ▸ h3 M))
  simpa using this

/-- **Extension with prescribed cardinals** in an affine space over an infinite field `K` with at most
`#K` points. The prescribed cardinals lie between `2` and `#K`. -/
theorem extension_cardinal [Infinite K] (hP : #P ≤ #K) (κ : AffineSubspace K P → Cardinal.{u})
    (hκ2 : ∀ L, finrank K L.direction = 1 → 2 ≤ κ L)
    (hκK : ∀ L, finrank K L.direction = 1 → κ L ≤ #K) (A : Set P) (hA : #A < #K)
    (hAκ : ∀ L : AffineSubspace K P, finrank K L.direction = 1 → #↥((L : Set P) ∩ A) ≤ κ L) :
    ∃ M : Set P, A ⊆ M ∧ ∀ L : AffineSubspace K P, finrank K L.direction = 1 →
      #↥((L : Set P) ∩ M) = κ L := by
  have hK := aleph0_le_mk K
  obtain ⟨M, hAM, hM⟩ := extension_incidence
    (Λ := {L : AffineSubspace K P // finrank K L.direction = 1}) (fun L => (L.1 : Set P)) hK
    (mk_lines_le.trans ((mul_le_mul' hP hP).trans (mul_eq_self hK).le))
    (fun L => mk_le_mk_line L.2)
    (fun L M hLM p hp q hq => by
      by_contra hpq
      exact hLM (Subtype.ext (line_unique L.2 M.2 hpq hp.1 hq.1 hp.2 hq.2)))
    (fun L => κ L.1) (fun L => hκ2 _ L.2) (fun L => hκK _ L.2) A hA (fun L => hAκ _ L.2)
  exact ⟨M, hAM, fun L hL => hM ⟨L, hL⟩⟩

/-- A finite-dimensional space over an infinite field `K` has at most `#K` points. -/
theorem mk_le_of_finite [Infinite K] [Module.Finite K V] : #V ≤ #K := by
  rw [mk_congr (finBasis K V).equivFun.toEquiv]
  have h : #(Fin (finrank K V) → K) = #K ^ finrank K V := by
    rw [mk_arrow, mk_fin, lift_natCast, lift_uzero, power_natCast]
  exact h.trans_le (power_nat_le (aleph0_le_mk K))

end TwoPointSets.Proofs
