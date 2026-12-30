/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.ConeSteps
public import LacunaryHyperbolicCone.Bridge

@[expose] public section

/-!
# The cone of `H` has more than one point

The cycle of the relator `R (2n)` embeds isometrically in `H` and has length at least `2n`, so it
contains two points at distance `n`.
-/

namespace LacunaryHyperbolic

open Relators Assembly CellGeometry

namespace Cone

theorem wordLength_unbounded {R : ℕ → Word} (hR : ClassicalData R)
    (hm : StrictMono fun n ↦ (R n).length) (n : ℕ) :
    ∃ g : HR R, n ≤ (pgen (hrels R)).wordLength g := by
  have hle : 2 * n ≤ rho R (2 * n) := hm.le_apply
  refine ⟨(Bridge.iso hR).symm ((cv hR (1, 2 * n) 0)⁻¹ * cv hR (1, 2 * n) (n : ZMod _)), ?_⟩
  rw [Bridge.wordLength_eq hR, MulEquiv.apply_symm_apply, cv_dist, sub_zero,
    ZMod.valMinAbs_natCast_of_le_half (by change n ≤ rho R (2 * n) / 2; omega), Int.natAbs_natCast]

/-- The cone of `H` has more than one point. -/
theorem coneNontrivial : ConeNontrivial := fun _ _ hR hE _ hω M ↦
  nontrivial_wm _ (esc_pos hR hE) (esc_top hR hE) hω (wordLength_unbounded hR hE.mono) M

end Cone

end LacunaryHyperbolic
