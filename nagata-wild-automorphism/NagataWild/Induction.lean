/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.TameReduction
public import NagataWild.Prop54

/-!
# The reduction criterion for tame automorphisms

The results of §§3–5 provide the `Inputs` of the induction. They give a form of Kuroda's criterion
with the fixed weights `(√2, 1, √3)` and quasi Shestakov–Umirbaev reductions.
-/

@[expose] public noncomputable section

open MvPolynomial Nagata
namespace NagataWild
variable {k : Type*} [Field k]

namespace Induct

variable {F : Fin 3 → P k} {s : ℕ} {δ : ℝ}

/-- (6.1) implies (5.2). -/
lemma H61.h52 (h : H61 F s δ) (hF : Indep3 F) : H52 F s δ :=
  ⟨hF, h.odd, h.s3, h.d0, h.d1, by linarith [h.lo, gr2_pos hF.i01], h.hi, h.ni⟩

/-- (6.1) implies (5.5). -/
lemma H61.h55 (h : H61 F s δ) (hF : Indep3 F) : H55 F s δ := by
  have h1 : 0 < δ := (h.h52 hF).δpos
  have h2 : 0 < gr3 (F 0) (F 1) (F 2) := Brackets.gr3_pos hF
  have := lt_min h1 h2
  unfold H55; linarith [h.lo]

theorem inputs [CharZero k] : Inputs k where
  l33 := by
    intro f g φ hi hφ hF hlt hle hn
    obtain ⟨s, h1, h2, h3, h4, _, h5⟩ := lemma_3_3_ii hi hφ hF hlt hle hn
    exact ⟨s, h1, h2, h3, h4, h5⟩
  p6 := fun h => p6 h
  p44 := fun h hq hle ht => p44 h hq hle ht
  p52 := fun h h1 h2 h3 => p52 h h1 h2 h3
  p53 := fun hF h hq hlt => prop_5_3 (h.h52 hF)
    (by linarith [h.lo, Brackets.gr3_pos hF]) (by rwa [← others_1]) hlt
  p54 := fun hF h hq hlt hN =>
    have h54 := prop_5_4 (h.h52 hF) (h.h55 hF) hq hlt
    ⟨h54.1, h54.2 hN⟩

end Induct

/-- A tame automorphism whose degree for the weights `(√2, 1, √3)` exceeds `√2 + 1 + √3` admits an
elementary reduction or a quasi Shestakov–Umirbaev reduction. This is weaker than Theorem 2.1 of
Kuroda, which allows arbitrary positive weights and gives a reduction with (SU1)–(SU6). -/
theorem tame_reducible [CharZero k] {e : P k ≃ₐ[k] P k} (he : e ∈ tame k)
    (h : weightSum < grT (coords e)) : AdmitsElem (coords e) ∨ AdmitsQSU (coords e) :=
  Induct.reducible_of Induct.inputs he h

end NagataWild
