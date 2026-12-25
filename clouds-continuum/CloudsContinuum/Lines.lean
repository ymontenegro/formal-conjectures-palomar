/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CloudsContinuum.Basic

/-!
# Lines of a real normed space

A line is an affine subspace whose direction has dimension 1.
-/

@[expose] public section

open Module

namespace Clouds.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finrank_line {p q : E} (h : p ≠ q) : finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_rev]
  exact finrank_span_singleton (vsub_ne_zero.2 h.symm)

/-- Two distinct points of a line determine it. -/
lemma eq_line {L : AffineSubspace ℝ E} (hL : finrank ℝ L.direction = 1) {p q : E}
    (hp : p ∈ L) (hq : q ∈ L) (h : p ≠ q) : line[ℝ, p, q] = L := by
  have : FiniteDimensional ℝ L.direction := finite_of_finrank_pos (by omega)
  have hle : line[ℝ, p, q] ≤ L := affineSpan_pair_le_of_mem_of_mem hp hq
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    ((finrank_line h).trans hL.symm)

/-- Two distinct lines share at most one point. -/
lemma eq_point {L M : AffineSubspace ℝ E} (hL : finrank ℝ L.direction = 1)
    (hM : finrank ℝ M.direction = 1) (hLM : L ≠ M) {p q : E} (h1 : p ∈ L) (h2 : q ∈ L)
    (h3 : p ∈ M) (h4 : q ∈ M) : p = q := by
  by_contra h
  exact hLM ((eq_line hL h1 h2 h).symm.trans (eq_line hM h3 h4 h))

end Clouds.Proofs
