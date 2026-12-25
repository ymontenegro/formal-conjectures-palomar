/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Clouds
-/

@[expose] public section

namespace Clouds

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `C` is a cloud around `a`: every line through `a` meets `C` in a finite set. A line is an affine
subspace whose direction has dimension 1. -/
def IsCloud {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) (C : Set E) : Prop :=
  ∀ L : AffineSubspace ℝ E, a ∈ L → Module.finrank ℝ L.direction = 1 →
    ((L : Set E) ∩ C).Finite

end Clouds
